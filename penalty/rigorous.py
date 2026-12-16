"""Rational arithmetic and directed rounding of output."""
from fractions import Fraction as Q
from math import comb, isqrt
import json
from pathlib import Path

ZERO = Q(0)
ONE = Q(1)
CORE100 = tuple(range(8,31,2))
OUTER100 = tuple(range(30,41,2)) + tuple(range(45,96,5))


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def exact(path):
    return json.loads(Path(path).read_text(), parse_float=Q)


def dot(a,b):
    return sum((v*w for v,w in zip(a,b,strict=True)),ZERO)


def up_sqrt(t, p=25):
    require(t>=0,"negative radicand")
    n=10**p
    u=isqrt(t.numerator*n*n // t.denominator)
    return Q(u+int(u*u*t.denominator!=t.numerator*n*n), n)


def outward(t, upper, digits=12):
    n=10**digits
    k=-((-t*n)//1) if upper else (t*n)//1
    return ("-" if k<0 else "")+f"{abs(k)//n}.{abs(k)%n:0{digits}d}"
