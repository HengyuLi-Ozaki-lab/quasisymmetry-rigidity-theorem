"""Recompute the final two endpoint certificates directly over Z[H,Y,J].

Only read W0Ua/TerminalUa.lean, W0Ua/Check0Ua.lean and W0Ua/Check1Ua.lean.
Parse infix rows independently from constructor trees. Never execute these
inputs or import the producer, any symbolic package, or Lean.
This checks the integer identities, not the derivation of the rows.
"""

import ast
import sys
import hashlib
import re
from pathlib import Path

SOURCE = Path(__file__).resolve().parents[1] / "W0Ua"
ZERO = (0, 0, 0)


def read(name):
    raw = (SOURCE / name).read_bytes()
    print("source", name, "sha256", hashlib.sha256(raw).hexdigest())
    return raw.decode("utf-8")


def constant(value):
    assert type(value) is int
    return {ZERO: value} if value else {}


def letter(index):
    # W0Ua/BezoutUa.lean, point. Fail on any unrecognized slot.
    assert index in (3, 4, 5)
    return {tuple(int(index == i) for i in (3, 4, 5)): 1}


def add(a, b):
    out = a.copy()
    for term, coefficient in b.items():
        out[term] = out.get(term, 0) + coefficient
    return {k: v for k, v in out.items() if v}


def multiply(a, b):
    out = {}
    for (p, q, r), u in a.items():
        for (i, j, k), v in b.items():
            term = (p + i, q + j, r + k)
            out[term] = out.get(term, 0) + u * v
    return {k: v for k, v in out.items() if v}


def negate(a):
    return {k: -v for k, v in a.items()}


def subtract(a, b):
    return add(a, negate(b))


def power(a, n):
    assert type(n) is int and n >= 0
    out = constant(1)
    for _ in range(n):
        out = multiply(out, a)
    return out


def infix(node):
    if isinstance(node, ast.Name):
        return letter({"H": 3, "Y": 4, "J": 5}[node.id])
    if isinstance(node, ast.Constant):
        return constant(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return negate(infix(node.operand))
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            return power(infix(node.left), node.right.value)
        op = {ast.Add: add, ast.Mult: multiply, ast.Sub: subtract}[type(node.op)]
        return op(infix(node.left), infix(node.right))
    raise ValueError(node)


def prefix(text):
    tokens = iter(re.findall(r"\(\.[a-z]+|\d+|\)|\S", text))

    def expr():
        op = next(tokens)
        if op == "(.neg":
            result = negate(expr())
        elif op == "(.lit":
            result = constant(int(next(tokens)))
        elif op == "(.atom":
            result = letter(int(next(tokens)))
        elif op == "(.pow":
            result = power(expr(), int(next(tokens)))
        else:
            result = {"(.add": add, "(.sub": subtract, "(.mul": multiply}[op](expr(), expr())
        assert next(tokens) == ")"
        return result

    result = expr()
    assert not list(tokens)
    return result


def definition(source, header):
    matches = re.findall(
        r"^noncomputable def " + re.escape(header) + r" :=\s*([^\n]+)\n(?=\n)",
        source, re.M
    )
    assert len(matches) == 1, header
    return matches[0].strip()


def check(rows, index):
    text = read("Check" + index + "Ua.lean")
    expected = int(definition(text, "rhs" + index + " : ℕ"))
    total = {}
    for key in "ABCD":
        row = index + key
        expression = definition(rows, "row" + row + " (H Y J : F) : F")
        expanded = infix(ast.parse(expression.replace("^", "**"), mode="eval").body)
        tree = prefix(definition(text, "src" + row + " : Term55"))
        multiplier = prefix(definition(text, "mult" + row + " : Term55"))
        assert expanded == tree, row
        print(row, "infix == tree", "row terms/degree", len(tree), max(map(sum, tree)),
              "multiplier terms/degree", len(multiplier), max(map(sum, multiplier)))
        total = add(total, multiply(expanded, multiplier))
    assert expected > 0 and total == constant(expected), index
    encoded = str(expected).encode("ascii")
    print(index, "support", sorted(total), "equals rhs", "positive", "digits", len(encoded),
          "sha256(decimal rhs)", hashlib.sha256(encoded).hexdigest())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if len(sys.argv) == 2:
        SOURCE = Path(sys.argv[1])
    rows = read("TerminalUa.lean")
    for index in ("0", "1"):
        check(rows, index)
    print("PASS integer identities for both stationary endpoint labels")
