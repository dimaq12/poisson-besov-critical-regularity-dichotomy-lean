"""Floating-point tests of the estimates of the paper for boundary dimension one.

Fourier transforms are normalised by exp(-2 pi i x xi), as in the Lean files.  The boundary functions are
trains of wave packets with frequencies (7/8) 2^k and positions k * SEP, 1 <= k <= M; SEP = 0 is used for
p >= 2 and SEP = 64 for p < 2.  Every test compares a computed number with a bound and can fail.  The
results are written to poisson_besov_critical_dichotomy_verification.json.  Nothing here is part of a proof.
"""
import itertools
import json
import sys
from pathlib import Path

import numpy as np

OUT = Path(__file__).resolve().parent / "poisson_besov_critical_dichotomy_verification.json"
RIN, ROUT = 1 / 32, 1 / 16
checks = {}


def record(name, ok, **data):
    checks[name] = {"ok": bool(ok), **data}


def smooth_step(t):
    """Zero for t <= 0, one for t >= 1, smooth."""
    f = lambda u: np.where(u > 0, np.exp(-1 / np.where(u > 0, u, 1.0)), 0.0)
    return f(t) / (f(t) + f(1 - t))


def bump(xi):
    return smooth_step((ROUT - np.abs(xi)) / (ROUT - RIN))


def cutoff(xi):
    """One for |xi| <= 1, zero for |xi| >= 3/2."""
    return smooth_step((1.5 - np.abs(xi)) / 0.5)


def phi(k, xi):
    return cutoff(xi) if k == 0 else cutoff(xi / 2**k) - cutoff(xi / 2 ** (k - 1))


class Grid:
    def __init__(self, length, top):
        self.n = int(2 ** np.ceil(np.log2(length * 2.5 * top)))
        self.length = length
        self.dx = length / self.n
        self.xi = np.fft.fftfreq(self.n, self.dx)

    def inverse(self, hat):
        return np.fft.ifft(hat) / self.dx

    def norm(self, u, p):
        return float((np.sum(np.abs(u) ** p) * self.dx) ** (1 / p))


def tau(mu, xi):
    return np.sqrt(1 + mu**2 + (2 * np.pi * xi) ** 2)


def train_hat(grid, M, sep):
    hat = np.zeros(grid.n, complex)
    shift = grid.length / 4
    for k in range(1, M + 1):
        hat += np.exp(-2j * np.pi * grid.xi * (shift + k * sep)) * bump(grid.xi - 0.875 * 2**k)
    return hat


def besov(grid, hat, s, p, q, top):
    terms = [2 ** (k * s) * grid.norm(grid.inverse(phi(k, grid.xi) * hat), p) for k in range(top + 2)]
    return float(sum(t**q for t in terms) ** (1 / q))


def half_space_norm(grid, hat, mu, p, nodes=24):
    """L^p norm on the half-space: Gauss-Laguerre quadrature in the normal variable, after removing the
    factor exp(-p <mu> y)."""
    b = np.sqrt(1 + mu**2)
    t, w = np.polynomial.laguerre.laggauss(nodes)
    y = t / (p * b)
    vals = [grid.norm(grid.inverse(np.exp(-(tau(mu, grid.xi) - b) * yy) * hat), p) ** p for yy in y]
    return float((np.dot(w, vals) / (p * b)) ** (1 / p))


def subordination():
    worst = 0.0
    for a in (0.5, 1.0, 3.0):
        for y in (0.2, 1.0, 2.5):
            u = np.linspace(-30, 30, 400001)
            t = np.exp(u)
            f = y / (2 * np.sqrt(np.pi)) * t**-0.5 * np.exp(-(y**2) / (4 * t) - t * a * a)
            worst = max(worst, abs(np.trapezoid(f, u) - np.exp(-a * y)))
    record("subordination_formula", worst < 1e-9, max_error=worst)


def growth(name, p, q, sep, Ms):
    """At s = 0 and mu = 2^M the quotient is at least c M^delta, delta = max(1/2,1/p) - 1/q.  It is tested
    that this holds with the constant c attained at M = 1.  For these small M the quotients divided by
    M^delta still increase; no statement about their limit is tested.  In the control case delta = 0 it is
    tested that the quotient does not exceed the constant 2 p^(-1/p) of the upper bound for p = q = 2."""
    delta = max(0.5, 1 / p) - 1 / q
    ratios, scaled, norm_err = [], [], 0.0
    for M in Ms:
        g = Grid(512 if sep == 0 else 256 + sep * M * 4 / 3, 2**M)
        hat = train_hat(g, M, sep)
        mu = 2.0**M
        single = g.norm(g.inverse(train_hat(g, 1, 0)), p)
        bes = besov(g, hat, 0.0, p, q, M)
        norm_err = max(norm_err, abs(bes / (single * M ** (1 / q)) - 1))
        r = np.sqrt(1 + mu**2) ** (1 / p) * half_space_norm(g, hat, mu, p) / bes
        ratios.append(float(r))
        scaled.append(float(r / M**delta))
    if delta > 0:
        ok = all(b > a for a, b in zip(ratios, ratios[1:])) and min(scaled) >= scaled[0] * (1 - 1e-9)
    else:
        ok = max(ratios) <= 2 * p ** (-1 / p)
    record(name, ok, p=p, q=q, M=list(Ms), predicted_exponent=delta, ratios=ratios, scaled=scaled)
    record(name + "_besov_norm_formula", norm_err < 1e-6, max_relative_error=norm_err)


def bounded_positive(s, p):
    ratios = []
    for M in range(1, 9):
        g = Grid(512, 2**M)
        hat = train_hat(g, M, 0)
        mu = 2.0**M
        ratios.append(np.sqrt(1 + mu**2) ** (1 / p) * half_space_norm(g, hat, mu, p)
                      / besov(g, hat, s, p, p, M))
    bound = p ** (-1 / p) / (1 - 2 ** (-s))
    record(f"uniform_bound_s_{s}_p_{p}", max(ratios) <= bound, bound=bound, ratios=ratios)


def contraction():
    rng = np.random.default_rng(7)
    g = Grid(128, 16)
    worst = 0.0
    for p in (1.0, 1.5, 2.0, 4.0):
        for mu in (0.0, 1.0, 5.0):
            for y in (0.05, 0.4):
                hat = (rng.normal(size=g.n) + 1j * rng.normal(size=g.n)) * np.exp(-((g.xi / 4) ** 2))
                left = g.norm(g.inverse(np.exp(-tau(mu, g.xi) * y) * hat), p)
                right = np.exp(-np.sqrt(1 + mu**2) * y) * g.norm(g.inverse(hat), p)
                worst = max(worst, left / right)
    record("contraction_on_Lp", worst <= 1 + 1e-12, max_ratio=worst)


def rademacher(p):
    """One boundary mode of low frequency.  The p-th moment over the signs is at least the sum over k of the
    integrals of the k-th term over the layer 2^(-k-1) < y <= 2^(-k), and the moment of the data is at most
    J^(p/2); so the quotient is at least (that sum)^(1/p) J^(-1/2)."""
    u = np.linspace(-26 * np.log(2), 6, 12001)
    y = np.exp(u)
    per_J, quotient, layers, ok = [], [], 0.0, True
    for J in range(1, 13):
        f = np.array([np.sqrt(1 + 4.0 ** (j + 1)) ** (1 / p) * np.exp(-np.sqrt(1 + 4.0 ** (j + 1)) * y)
                      for j in range(J)])
        signs = np.array(list(itertools.product((1, -1), repeat=J)))
        num = den = 0.0
        for block in np.array_split(signs, max(1, len(signs) // 256)):
            num += np.sum(np.trapezoid(np.abs(block @ f) ** p * y, u, axis=1))
            den += np.sum(np.abs(block.sum(axis=1)) ** p)
        num /= len(signs)
        den /= len(signs)
        b = np.sqrt(1 + 4.0**J)
        layers += (np.exp(-p * b * 2.0 ** (-J - 1)) - np.exp(-p * b * 2.0**-J)) / p
        ok = ok and num >= layers and den <= J ** (p / 2) * (1 + 1e-12)
        per_J.append(num / J)
        quotient.append((num / den) ** (1 / p))
    fit = float(np.polyfit(np.log(np.arange(4, 13)), np.log(quotient[3:]), 1)[0])
    record(f"rademacher_p_{p}", ok, moment_over_J=per_J, layer_bound_over_J=layers / 12, quotient=quotient, fitted_exponent=fit,
           predicted_exponent=1 / p - 0.5)


def normal_functional():
    """The function a -> int exp(-a t) psi^(N)(t) dt = a^N int exp(-a t) psi(t) dt is positive on [1, 3]."""
    t = np.linspace(1, 2, 200001)[1:-1]
    s = 2 * t - 3
    psi = np.exp(-1 / (1 - s**2))
    d2 = np.gradient(np.gradient(psi, t), t)
    err, low = 0.0, np.inf
    for a in np.linspace(1, 3, 9):
        left, right = np.trapezoid(np.exp(-a * t) * d2, t), a**2 * np.trapezoid(np.exp(-a * t) * psi, t)
        err, low = max(err, abs(left - right)), min(low, right)
    record("normal_functional", err < 1e-4 * low and low > 0, max_error=err, minimum=low)


def main():
    subordination()
    contraction()
    growth("growth_p4_q4", 4.0, 4.0, 0, range(1, 10))
    growth("growth_p3_q6", 3.0, 6.0, 0, range(1, 10))
    growth("growth_p2_q4", 2.0, 4.0, 0, range(1, 10))
    growth("growth_p1.5_q2", 1.5, 2.0, 64, range(1, 9))
    growth("control_p2_q2", 2.0, 2.0, 0, range(1, 10))
    bounded_positive(0.25, 4.0)
    bounded_positive(0.5, 3.0)
    rademacher(1.25)
    rademacher(1.0)
    normal_functional()
    ok = all(c["ok"] for c in checks.values())
    OUT.write_text(json.dumps({"all_ok": ok, "checks": checks}, indent=1) + "\n")
    for name, c in checks.items():
        print(name, c["ok"])
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
