"""Direct least squares on a physical angular grid, with independent inputs.

This file uses no forward calculation from direction.py. It reconstructs
the rows from the algebraic records, samples fields, and cancels homogeneous
solutions in the sampled field vector by ordinary least squares.
"""
from fractions import Fraction
import json
from pathlib import Path
import numpy as np

DATABASE = Path(__file__).resolve().parent/"witness"/"algebra.json"


def equations(case):
    a = json.loads(DATABASE.read_text())[case]
    e = float(Fraction(a["e4"]))**.25
    return np.array([[sum(float(Fraction(x))*e**j for j, x in enumerate(c))
                      for c in row] for row in a["rows"]])


def sampled(radius):
    # Gauss-Legendre in flux, uniform trigonometric quadrature in both angles.
    u, w = np.polynomial.legendre.leggauss(5)
    r = np.sqrt((u+1)/2)[:, None, None]*radius
    pol = np.arange(11)[None, :, None]*2*np.pi/11
    phase = np.arange(7)[None, None, :]*2*np.pi/7
    c = np.cos(phase)
    s = np.sin(phase)
    components = [c, r*np.cos(pol)*c, r*np.sin(pol)*s, r**2*c, r**2*np.cos(2*pol)*c,
                  r**2*np.sin(2*pol)*s, r**3*np.cos(pol)*c, r**3*np.sin(pol)*s,
                  r**3*np.cos(3*pol)*c, r**3*np.sin(3*pol)*s]
    return np.stack(np.broadcast_arrays(*components), -1).reshape(-1, 10) * (
        np.sqrt(w/154).repeat(77)[:, None])


def direct(case, radius):
    eq = equations(case)
    a = eq[:, :10]
    free = np.linalg.svd(a, full_matrices=True)[2][3:].T
    base = np.linalg.lstsq(a, -eq[:, 10:], rcond=None)[0]
    f = sampled(radius)
    y = base + free @ np.linalg.lstsq(f @ free, -f @ base, rcond=None)[0]
    v = f @ y
    return v.T @ v, y


if __name__ == "__main__":
    for name in json.loads(DATABASE.read_text()):
        q, _ = direct(name, .1)
        print(name, "R=0.1 principal RMS", np.sqrt(np.linalg.eigvalsh(q)))
