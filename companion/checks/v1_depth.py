"""Sparse straight-line polynomials for the six Frenet compatibility rows of LR.

Basis variables k0,k1,... and S0,S1,... denote genuine arclength derivatives.
Only the two inverse inputs a^-1,k0^-1 and rational numbers occur.
"""

import argparse
import hashlib
import json
from functools import cache
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


class Circuit:
    def __init__(self):
        self.nodes = []
        self.index = {}
        self.zero = self.constant(0)
        self.one = self.constant(1)

    def intern(self, entry):
        if entry not in self.index:
            self.index[entry] = len(self.nodes)
            self.nodes.append(entry)
        return self.index[entry]

    def constant(self, q):
        return self.intern(("c", Fraction(q)))

    def var(self, name):
        return self.intern(("var", name))

    def add(self, x, y):
        if x == self.zero:
            return y
        if y == self.zero:
            return x
        f, g = self.nodes[x], self.nodes[y]
        if f[0] == g[0] == "c":
            return self.constant(f[1] + g[1])
        if x == y:
            return self.mult(self.constant(2), x)
        return self.intern(("+", *sorted((x, y))))

    def mult(self, x, y):
        if self.zero in (x, y):
            return self.zero
        if x == self.one:
            return y
        if y == self.one:
            return x
        f, g = self.nodes[x], self.nodes[y]
        if f[0] == g[0] == "c":
            return self.constant(f[1] * g[1])
        return self.intern(("*", *sorted((x, y))))

    @cache
    def diff(self, x):
        op, *args = self.nodes[x]
        if op == "c":
            return self.zero
        if op == "var":
            name = args[0]
            if name == "ik":
                inv2 = self.mult(x, x)
                return self.mult(self.constant(-1), self.mult(inv2, self.var("k1")))
            if name[0] in "kS" and name[1:].isdigit():
                return self.var(name[0] + str(1 + int(name[1:])))
            return self.zero
        a, b = args
        if op == "+":
            return self.add(self.diff(a), self.diff(b))
        return self.add(self.mult(self.diff(a), b), self.mult(a, self.diff(b)))

    @cache
    def partial(self, x, name):
        op, *args = self.nodes[x]
        if op == "c":
            return self.zero
        if op == "var":
            assert name not in ("a", "k0")
            return self.one if args[0] == name else self.zero
        a, b = args
        if op == "+":
            return self.add(self.partial(a, name), self.partial(b, name))
        return self.add(
            self.mult(self.partial(a, name), b), self.mult(a, self.partial(b, name))
        )

    @cache
    def variables(self, x):
        op, *args = self.nodes[x]
        if op == "c":
            return frozenset()
        if op == "var":
            return frozenset(args)
        return self.variables(args[0]) | self.variables(args[1])

    @cache
    def degree(self, x, d):
        op, *args = self.nodes[x]
        if op == "c":
            return 0
        if op == "var":
            return int(args[0] in (f"k{d}", f"S{d}"))
        a, b = (self.degree(u, d) for u in args)
        return max(a, b) if op == "+" else a + b

    def serial(self, outputs):
        needed = set()

        def visit(n):
            if n in needed:
                return
            needed.add(n)
            op, *args = self.nodes[n]
            if op in ("+", "*"):
                for k in args:
                    visit(k)

        for n in outputs:
            visit(n)
        ix = {old: new for new, old in enumerate(sorted(needed))}
        rows = []
        for i in sorted(needed):
            op, *args = self.nodes[i]
            if op == "c":
                rows.append([op, str(args[0])])
            elif op == "var":
                rows.append([op, args[0]])
            else:
                rows.append([op, *(ix[k] for k in args)])
        return {"nodes": rows, "outputs": dict(zip(NAMES, (ix[i] for i in outputs)))}


class Label(dict):
    """Sparse ordinary monomials X^i Y^j with SLP node IDs as coefficients."""

    ring = None

    def __add__(self, b):
        if not isinstance(b, Label):
            return NotImplemented
        add = self.ring.add
        p = Label(self)
        for m, c in b.items():
            p[m] = add(p.get(m, self.ring.zero), c)
            if p[m] == self.ring.zero:
                del p[m]
        return p

    def __neg__(self):
        return self.scale(self.ring.constant(-1))

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        vals = Label()
        for (i, j), u in self.items():
            for (h, k), v in b.items():
                m = (i + h, j + k)
                if sum(m) <= 4:
                    vals[m] = self.ring.add(
                        vals.get(m, self.ring.zero), self.ring.mult(u, v)
                    )
        return vals

    def scale(self, u):
        if u == self.ring.zero:
            return Label()
        return Label((m, self.ring.mult(c, u)) for m, c in self.items())

    def ds(self):
        return Label(
            (m, d)
            for m, c in self.items()
            if (d := self.ring.diff(c)) != self.ring.zero
        )

    def part(self, n):
        return Label((m, c) for m, c in self.items() if sum(m) == n)

    def grad(self, j):
        p = Label()
        for m, c in self.items():
            if m[j]:
                l = list(m)
                l[j] -= 1
                p[tuple(l)] = self.ring.mult(c, self.ring.constant(m[j]))
        return p

    def integral(self, j):
        p = Label()
        for m, c in self.items():
            if sum(m) < 4:
                l = list(m)
                l[j] += 1
                p[tuple(l)] = self.ring.mult(c, self.ring.constant(Fraction(1, l[j])))
        return p


NAMES = ("R", "Y3", "X3", "F1", "F2", "F3")
DEPTHS = (3, 5, 6, 8, 7, 9)


def rows(B):
    Label.ring = B

    def cst(q):
        return Label({(0, 0): B.constant(q)})

    def gen(n):
        return Label({(0, 0): B.var(n)})

    def Xd(i, j):
        return Label({(i, j): B.one})

    def form(n, d):
        return Label(((d - j, j), B.var(n + "_" + str(j))) for j in range(d + 1))

    def dot(v, w):
        return sum((a * b for a, b in zip(v, w)), Label())

    X, Y = Xd(1, 0), Xd(0, 1)
    k, S, ik, a, b, ia, lam, K, n2, C2 = map(
        gen, ("k0", "S0", "ik", "a", "b", "ia", "lam", "K", "n2", "C2")
    )
    m2, p2, m3, f3, f4 = [
        form(n, d) for n, d in [("m2", 2), ("p2", 2), ("m3", 3), ("f3", 3), ("f4", 4)]
    ]
    half = cst(Fraction(1, 2))
    psi = (b * X * X + a * Y * Y) * half
    tau = (lam - a * ik * ik - k * k * (b + a * S * S + S.ds())) * half
    c1 = -(lam + K) * half
    M = cst(1) - X + m2 + m3
    I = cst(1) + X + m2 + p2 + c1 * psi + m3 + f3 + f4
    im = cst(1)
    for _ in range(4):
        im = cst(1) + (cst(1) - M) * im
    w1 = K * X
    w2 = lam * m2 - c1 * p2 - n2 * psi
    w3 = lam * m3 - c1 * f3 + (n2 - c1 * c1 - cst(4) * C2) * X * psi
    t, u, v = Label(), X * ik, k * (S * X + Y)

    def field():
        V = [cst(1) + t.ds() - k * u, u.ds() + k * t - tau * v, v.ds() + tau * u]
        A = [p.grad(0) for p in (t, u, v)]
        H = [p.grad(1) for p in (t, u, v)]
        phys = [im * (I * ds - a * Y * dx + b * X * dy) for ds, dx, dy in zip(V, A, H)]
        J = sum(
            (
                V[i]
                * (A[(i + 1) % 3] * H[(i + 2) % 3] - A[(i + 2) % 3] * H[(i + 1) % 3])
                for i in range(3)
            ),
            Label(),
        )
        return dot(phys, V), dot(phys, A), dot(phys, H), J

    out = []
    for d, target, density, radial, curl, indices in [
        (2, c1 * psi, -X, Label(), w1, [(1, 0)]),
        (3, Label(), m2, Y * w1.integral(0), w2, [(0, 2), (2, 0)]),
        (4, C2 * psi * psi, m3, Y * w2.integral(0), w3, [(1, 2), (0, 3), (3, 0)]),
    ]:
        _, bx, by, _ = field()
        t += (radial - (X * bx + Y * by).part(d)) * cst(Fraction(1, d))
        bs, _, _, _ = field()
        u += (bs.part(d) - target) * ik * half
        _, _, _, J = field()
        v += (density - J.part(d - 1)).integral(1) * k
        _, bx, by, _ = field()
        e = (by.grad(0) - bx.grad(1)).part(d - 1) - curl
        v += Xd(d, 0).scale(e[(d - 2, 1)]) * ik * ia * cst(Fraction(1, d * (d - 1)))
        _, bx, by, _ = field()
        e = (by.grad(0) - bx.grad(1)).part(d - 1) - curl
        out.extend(e[index] for index in indices)
    return out
