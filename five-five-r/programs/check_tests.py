#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# SPDX-License-Identifier: Apache-2.0
"""Standalone Python 3 (standard-library only) verifier for the five finite tests (C1)-(C5).

Computes all five arithmetic tests on primes 7 <= r < 10,000, cross-checks the fast
algorithms against the naive definitions on small primes (brute-force P^1(Z / r^2 Z)
for (C1) on 7 <= r <= 31; exact rational generalized Bernoulli numbers B_{n, chi_5}
for (C4) on 7 <= r <= 83; direct Omega_1/Omega_2 pairing vs closed-form T_k sums for
(C5) on all primes r == +-2 (mod 5)), and checks that the resulting list of covered
primes < 10,000 matches `Covered372.lean` element-for-element (all 372 entries).

Usage:
    python3 programs/check_tests.py            # full verification up to 10,000 (~15-25s)
    python3 programs/check_tests.py --hi 500   # quick check up to 500 (< 1s)
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from pathlib import Path
import re
import sys
import time


# ---------------------------------------------------------------------------
# Primes and primitive roots
# ---------------------------------------------------------------------------

def primes_range(lo: int, hi: int) -> list[int]:
    if hi < 2:
        return []
    sieve = bytearray(b"\x01") * (hi + 1)
    sieve[0] = sieve[1] = 0
    p = 2
    while p * p <= hi:
        if sieve[p]:
            sieve[p * p : hi + 1 : p] = b"\x00" * (((hi - p * p) // p) + 1)
        p += 1
    return [x for x in range(max(2, lo), hi + 1) if sieve[x]]


def prime_factors(n: int) -> list[int]:
    facs: list[int] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs


def primitive_root(r: int) -> int:
    phi = r - 1
    facs = prime_factors(phi)
    for g in range(2, r):
        if all(pow(g, phi // q, r) != 1 for q in facs):
            return g
    raise ValueError(f"No primitive root modulo {r}")


# ---------------------------------------------------------------------------
# (C1): Cyclotomic test in (Z / N Z)[zeta_5] where zeta_5^4 + zeta_5^3 + zeta_5^2 + zeta_5 + 1 = 0
# ---------------------------------------------------------------------------

def z5_mul(a: tuple[int, int, int, int], b: tuple[int, int, int, int], mod: int) -> tuple[int, int, int, int]:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    # Raw degree <= 6 product coefficients p0..p6
    p0 = a0 * b0
    p1 = a0 * b1 + a1 * b0
    p2 = a0 * b2 + a1 * b1 + a2 * b0
    p3 = a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
    p4 = a1 * b3 + a2 * b2 + a3 * b1
    p5 = a2 * b3 + a3 * b2
    p6 = a3 * b3
    # Reduce modulo z^4 + z^3 + z^2 + z + 1 (z^4 = -1 - z - z^2 - z^3, z^5 = 1, z^6 = z)
    c0 = (p0 + p5 - p4) % mod
    c1 = (p1 + p6 - p4) % mod
    c2 = (p2 - p4) % mod
    c3 = (p3 - p4) % mod
    return (c0, c1, c2, c3)


def z5_pow(base: tuple[int, int, int, int], exp: int, mod: int) -> tuple[int, int, int, int]:
    res = (1, 0, 0, 0)
    cur = base
    e = exp
    while e > 0:
        if e & 1:
            res = z5_mul(res, cur, mod)
        e >>= 1
        if e:
            cur = z5_mul(cur, cur, mod)
    return res


def res_deg(r: int) -> int:
    m = r % 5
    if m == 1:
        return 1
    if m == 4:
        return 2
    return 4


def lmap(a: tuple[int, int, int, int], r: int, m_exp: int) -> tuple[int, int, int, int]:
    N = r * r
    p = z5_pow(a, m_exp, N)
    return (((p[0] - 1) // r) % r, (p[1] // r) % r, (p[2] // r) % r, (p[3] // r) % r)


def z5_inv_t0_plus_zeta_mod_r(t0: int, r: int) -> tuple[int, int, int, int]:
    """Inverse of (t0 + zeta_5) in (Z / r Z)[zeta_5], where r does not divide t0^5 + 1.

    Since (t0^5 + 1) / (t0 + zeta) = t0^4 - t0^3 zeta + t0^2 zeta^2 - t0 zeta^3 + zeta^4
    and zeta^4 = -1 - zeta - zeta^2 - zeta^3:
      (t0 + zeta)^(-1) = ((t0^4 - 1) + (-t0^3 - 1) zeta + (t0^2 - 1) zeta^2 + (-t0 - 1) zeta^3) / (t0^5 + 1).
    """
    t2 = (t0 * t0) % r
    t3 = (t2 * t0) % r
    t4 = (t2 * t2) % r
    denom_inv = pow((t4 * t0 + 1) % r, -1, r)
    return (
        ((t4 - 1) * denom_inv) % r,
        ((-t3 - 1) * denom_inv) % r,
        ((t2 - 1) * denom_inv) % r,
        ((-t0 - 1) * denom_inv) % r,
    )


def rank_4xn_mod_r(cols: list[tuple[int, int, int, int]], r: int) -> int:
    """Rank over F_r of a 4 x k matrix given by its columns."""
    # Convert to 4 rows of length k
    k = len(cols)
    rows = [[cols[j][i] % r for j in range(k)] for i in range(4)]
    rank = 0
    for col in range(k):
        pivot = None
        for row in range(rank, 4):
            if rows[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col], -1, r)
        for j in range(col, k):
            rows[rank][j] = (rows[rank][j] * inv) % r
        for row in range(4):
            if row != rank and rows[row][col] != 0:
                fac = rows[row][col]
                for j in range(col, k):
                    rows[row][j] = (rows[row][j] - fac * rows[rank][j]) % r
        rank += 1
        if rank == 4:
            break
    return rank


def test_c1_fast(r: int) -> bool:
    """Evaluate (C1) via the residue-class linear systems proved in GenFermat/FiveFiveTests.lean."""
    f = res_deg(r)
    m_exp = r**f - 1
    N = r * r
    u = lmap((1, 1, 0, 0), r, m_exp)

    # Chart at infinity: (1 : r * s) has lambda = s * (1 - zeta).
    # For s != 0 we need 1 - zeta not in F_r * u.
    w_inf = (1, r - 1, 0, 0)
    if u != (0, 0, 0, 0) and rank_4xn_mod_r([w_inf, u], r) < 2:
        return False

    # Finite classes t = t0 + r * s, 0 <= t0 < r with r not dividing t0^5 + 1.
    for t0 in range(r):
        if (pow(t0, 5, r) + 1) % r == 0:
            continue
        la = lmap((t0, 1, 0, 0), r, m_exp)
        l_b = ((pow(t0 + 1, m_exp, N) - 1) // r) % r
        v0 = ((la[0] - l_b) % r, la[1], la[2], la[3])
        inv_b = pow(t0 + 1, -1, r)
        inv_a = z5_inv_t0_plus_zeta_mod_r(t0, r)
        w = ((inv_b - inv_a[0]) % r, (-inv_a[1]) % r, (-inv_a[2]) % r, (-inv_a[3]) % r)

        # Solve s * w - j * u + v0 == 0 (mod r).
        # System has a solution (s, j) iff rank([w, u, v0]) == rank([w, u]).
        rk_wu = rank_4xn_mod_r([w, u], r)
        rk_wuv = rank_4xn_mod_r([w, u, v0], r)
        if t0 == 0:
            # At t0 = 0, v0 = 0, so (s, j) = (0, 0) is a solution; it is unique in s iff rk_wu == 2
            # (or u == 0 and w != 0).
            if u == (0, 0, 0, 0):
                if w == (0, 0, 0, 0):
                    return False
            else:
                if rk_wu < 2:
                    return False
        else:
            if rk_wuv == rk_wu:
                # At least one solution (s, j) exists in this non-zero class -> (C1) fails!
                return False
    return True


def test_c1_brute(r: int) -> bool:
    """Evaluate CyclotomicTest directly from the definition in Statements.lean over P^1(Z / r^2 Z)."""
    f = res_deg(r)
    m_exp = r**f - 1
    N = r * r
    u_pow = z5_pow((1, 1, 0, 0), m_exp, N)
    u_pows = [z5_pow(u_pow, j, N) for j in range(r)]

    for t in range(N):
        if (pow(t, 5, r) + 1) % r == 0:
            continue
        lhs = z5_pow((t, 1, 0, 0), m_exp, N)
        tp1_m = pow(t + 1, m_exp, N)
        hit = any(lhs == ((tp1_m * up[0]) % N, (tp1_m * up[1]) % N, (tp1_m * up[2]) % N, (tp1_m * up[3]) % N) for up in u_pows)
        if hit and t != 0:
            return False

    for s in range(N):
        if (1 + pow(s, 5, r)) % r == 0:
            continue
        lhs = z5_pow((1, s, 0, 0), m_exp, N)
        sp1_m = pow(1 + s, m_exp, N)
        hit = any(lhs == ((sp1_m * up[0]) % N, (sp1_m * up[1]) % N, (sp1_m * up[2]) % N, (sp1_m * up[3]) % N) for up in u_pows)
        if hit and s != 0:
            return False

    return True


# ---------------------------------------------------------------------------
# (C2) & (C3): NonResidueFive and Wieferich
# ---------------------------------------------------------------------------

def test_c2(r: int) -> bool:
    return (r % 5) in (2, 3)


def is_wieferich(r: int) -> bool:
    return pow(2, r - 1, r * r) == 1


# ---------------------------------------------------------------------------
# (C4): Generalized Bernoulli numbers B_{n, chi_5}
# ---------------------------------------------------------------------------

def chi5(a: int) -> int:
    m = a % 5
    if m in (1, 4):
        return 1
    if m in (2, 3):
        return -1
    return 0


def bernoulli_table(max_n: int) -> list[Fraction]:
    """Exact ordinary Bernoulli numbers B_0, ..., B_{max_n} (Mathlib convention B_1 = -1/2)."""
    B: list[Fraction] = [Fraction(0)] * (max_n + 1)
    comb = [[0] * (max_n + 2) for _ in range(max_n + 2)]
    for i in range(max_n + 2):
        comb[i][0] = comb[i][i] = 1
        for j in range(1, i):
            comb[i][j] = comb[i - 1][j - 1] + comb[i - 1][j]
    B[0] = Fraction(1)
    for m in range(1, max_n + 1):
        s = sum(comb[m + 1][k] * B[k] for k in range(m))
        B[m] = -s / (m + 1)
    return B


def bchi5_exact(n: int, B: list[Fraction]) -> Fraction:
    """Exact B_{n, chi_5} = 5^(n - 1) * sum_{a=1}^5 chi_5(a) B_n(a / 5)."""
    comb_n = [1] * (n + 1)
    for k in range(1, n):
        comb_n[k] = comb_n[k - 1] * (n - k + 1) // k
    total = Fraction(0)
    for a in range(1, 6):
        c = chi5(a)
        if c == 0:
            continue
        x = Fraction(a, 5)
        # B_n(x) = sum_{k=0}^n C(n, k) B_k x^(n - k)
        val = Fraction(0)
        xp = Fraction(1)
        for k in range(n, -1, -1):
            val += comb_n[k] * B[k] * xp
            xp *= x
        total += c * val
    return (Fraction(5) ** (n - 1)) * total


def poly_mul_nonneg(u: list[int], w: list[int]) -> list[int]:
    """Multiply two polynomials with non-negative integer coefficients < 10^4, length <= 20000,
    using Kronecker substitution into CPython's Karatsuba big-int multiplication (6 bytes/coeff).
    """
    if not u or not w:
        return []
    # Max coefficient <= len(u) * (10^4)^2 < 10^12 < 2^48 (6 bytes per limb).
    B_BYTES = 6
    ub = b"".join(int(c).to_bytes(B_BYTES, "little") for c in u)
    wb = b"".join(int(c).to_bytes(B_BYTES, "little") for c in w)
    prod = int.from_bytes(ub, "little") * int.from_bytes(wb, "little")
    out_len = len(u) + len(w) - 1
    pb = prod.to_bytes(out_len * B_BYTES, "little")
    return [int.from_bytes(pb[i * B_BYTES : (i + 1) * B_BYTES], "little") for i in range(out_len)]


def bad_bernoulli_even_indices(r: int) -> list[int]:
    """Return all even n in [2, r - 1] with r | num(B_{n, chi_5}), via chirp transform mod r."""
    g = primitive_root(r)
    gi = pow(g, -1, r)
    cc = [sum(k * chi5(rho + r * k) for k in range(5)) % r for rho in range(5)]

    U = [0] * (r - 1)
    I_arr = [0] * (r - 1)
    pw = 1
    Ij = 1
    ij = 1
    for j in range(r - 1):
        I_arr[j] = Ij
        # Polrev(U) in GP places U[idx] at degree idx; here U_poly[r - 2 - j] is coeff of x^(r - 2 - j).
        U[r - 2 - j] = (cc[pw % 5] * Ij) % r
        pw = (pw * g) % r
        Ij = (Ij * ij) % r
        ij = (ij * gi) % r

    W = [0] * (2 * r - 3)
    Gk = 1
    gk2 = 1
    for k in range(2 * r - 3):
        W[k] = Gk
        Gk = (Gk * gk2) % r
        gk2 = (gk2 * g) % r

    P = poly_mul_nonneg(U, W)
    # E(m) = I_arr[m] * coeff(P, r - 2 + m) mod r for m = 0 .. r - 2.
    # For even n in [2, r - 1], B_{n, chi_5} == (n / 5) * E(n - 1) (mod r), and r >= 7 => gcd(n, 5r) divides 5.
    bad: list[int] = []
    for n in range(2, r, 2):
        m = n - 1
        e_m = (I_arr[m] * P[r - 2 + m]) % r
        if e_m == 0:
            bad.append(n)
    return bad


# ---------------------------------------------------------------------------
# (C5): Chabauty 2 x 2 determinant Delta(r) mod r
# ---------------------------------------------------------------------------

def delta_closed(r: int) -> int:
    """Compute Delta(r) = T_2(g-1) T_2(g-2) - T_1(g-1) T_3(g-2) mod r in O(r) time."""
    g = (r - 1) // 2
    # Modular inverses inv[1..g] in O(g) time
    inv = [0] * (g + 1)
    inv[1] = 1
    for i in range(2, g + 1):
        inv[i] = (r - (r // i) * inv[r % i] % r) % r

    # Accumulate for j1 = g - 1 (k = 1, 2) and j2 = g - 2 (k = 2, 3)
    j1 = g - 1
    j2 = g - 2
    t1_j1 = 0
    t2_j1 = 0
    t2_j2 = 0
    t3_j2 = 0

    c1 = 1  # C(j1, i) mod r
    c2 = 1  # C(j2, i) mod r
    pow4 = 1
    for i in range(j1 + 1):
        iv1 = inv[i + 1]
        iv2 = (iv1 * iv1) % r
        term1 = (c1 * pow4) % r
        t1_j1 = (t1_j1 + term1 * iv1) % r
        t2_j1 = (t2_j1 + term1 * iv2) % r
        if i <= j2:
            iv3 = (iv2 * iv1) % r
            term2 = (c2 * pow4) % r
            t2_j2 = (t2_j2 + term2 * iv2) % r
            t3_j2 = (t3_j2 + term2 * iv3) % r
            if i < j2:
                c2 = (c2 * (j2 - i) % r) * inv[i + 1] % r
        if i < j1:
            c1 = (c1 * (j1 - i) % r) * inv[i + 1] % r
        pow4 = (pow4 * 4) % r

    return (t2_j1 * t2_j2 - t1_j1 * t3_j2) % r


def delta_from_omega_pairings(r: int) -> int:
    """Independent computation of Omega_1(I) Omega_2(e) - Omega_1(e) Omega_2(I) mod r
    for primes r >= 7 with (5 / r) = -1 (i.e. r == +-2 mod 5).
    """
    assert test_c2(r)
    g = (r - 1) // 2
    inv = [0] * (g + 2)
    inv[1] = 1
    for i in range(2, g + 2):
        inv[i] = (r - (r // i) * inv[r % i] % r) % r

    # O1(x) = ((x + 5)^g + 1) / x: coeff of x^(m - 1) for m = 1..g is C(g, m) * 5^(g - m) mod r
    comb_g = [1] * (g + 1)
    for m in range(1, g + 1):
        comb_g[m] = (comb_g[m - 1] * (g - m + 1) % r) * inv[m] % r
    o1 = [(comb_g[m] * pow(5, g - m, r)) % r for m in range(1, g + 1)]

    # O2(x) = sum_{i=0}^{g-2} C(g-2, i) 5^(g-2-i) / (i+1)^2 x^i (padded with 0 at i = g - 1)
    comb_gm2 = [1] * (g - 1)
    for i in range(1, g - 1):
        comb_gm2[i] = (comb_gm2[i - 1] * (g - 2 - i + 1) % r) * inv[i] % r
    o2 = [
        (comb_gm2[i] * pow(5, g - 2 - i, r) % r) * (inv[i + 1] * inv[i + 1] % r) % r
        for i in range(g - 1)
    ] + [0]

    y0 = (pow(2, r - 1, r) * pow(5, (r + 1) // 2, r)) % r
    inv_y0 = pow(y0, -1, r)
    e_vec = [pow(20, m - 1, r) for m in range(1, g + 1)]
    I_vec = [(pow(20, m, r) * inv[m] % r) * inv_y0 % r for m in range(1, g + 1)]

    a = sum(o1[i] * I_vec[i] for i in range(g)) % r
    b = sum(o2[i] * e_vec[i] for i in range(g)) % r
    c = sum(o1[i] * e_vec[i] for i in range(g)) % r
    d = sum(o2[i] * I_vec[i] for i in range(g)) % r
    return (a * b - c * d) % r


# ---------------------------------------------------------------------------
# Self-tests and full scan
# ---------------------------------------------------------------------------

def parse_covered372(lean_path: Path) -> list[int]:
    text = lean_path.read_text(encoding="utf-8")
    m = re.search(r"def\s+covered372\s*:\s*List\s+Nat\s*:=\s*\[(.*?)\]", text, re.DOTALL)
    if not m:
        raise RuntimeError(f"Could not find `def covered372` in {lean_path}")
    return [int(x) for x in re.findall(r"\d+", m.group(1))]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hi", type=int, default=10000, help="Upper bound (exclusive: checks primes <= hi - 1)")
    parser.add_argument(
        "--all-c1",
        action="store_true",
        help="Run (C1) on all 1,226 primes even when (C2)-(C5) already fail (slower in pure Python)",
    )
    args = parser.parse_args()

    t0 = time.perf_counter()
    hi = args.hi - 1
    primes = primes_range(7, hi)
    print(f"Checking {len(primes)} primes r in [7, {hi}] ...")

    # 1. Self-test exact rational B_{n, chi_5} against chirp transform for 7 <= r <= 83
    B_tab = bernoulli_table(84)
    first_five = [str(bchi5_exact(2 * k, B_tab)) for k in range(1, 6)]
    assert first_five == ["4/5", "-8", "804/5", "-5776", "1651004/5"], f"Unexpected B_{{n,chi5}}: {first_five}"
    b_checks = 0
    for r in primes_range(7, min(83, hi)):
        bad_fast = set(bad_bernoulli_even_indices(r))
        bad_exact = {n for n in range(2, r, 2) if bchi5_exact(n, B_tab).numerator % r == 0}
        assert bad_fast == bad_exact, f"Bernoulli mismatch at r={r}: {bad_fast} vs {bad_exact}"
        b_checks += (r - 1) // 2
    print(f"  [PASS] Exact rational B_{{n,chi5}} self-test ({b_checks} pairs across 7 <= r <= {min(83, hi)})")

    # 2. Self-test brute-force P^1(Z/r^2 Z) against residue-class solver for 7 <= r <= 31
    c1_checks = 0
    for r in primes_range(7, min(31, hi)):
        assert test_c1_fast(r) == test_c1_brute(r), f"(C1) mismatch at r={r}"
        c1_checks += 1
    print(f"  [PASS] Brute-force P^1(Z / r^2 Z) self-test for (C1) ({c1_checks} primes, 7 <= r <= {min(31, hi)})")

    # 3. Evaluate all five tests across [7, hi]
    c1_fails: list[int] = []
    wieferich_primes: list[int] = []
    delta_zeros_pm2: list[int] = []
    covered: list[int] = []

    for r in primes:
        ok_c2 = test_c2(r)
        wf = is_wieferich(r)
        if wf:
            wieferich_primes.append(r)
        dc = delta_closed(r)
        if ok_c2:
            do = delta_from_omega_pairings(r)
            assert (dc == 0) == (do == 0), f"Delta definition vs closed-form zero mismatch at r={r}"
            if dc == 0:
                delta_zeros_pm2.append(r)
        bad_b = bad_bernoulli_even_indices(r)
        cand = ok_c2 and (not wf) and (not bad_b) and (dc != 0)
        if cand or args.all_c1 or r in (941, 1093, 3511):
            ok_c1 = test_c1_fast(r)
            if not ok_c1:
                c1_fails.append(r)
        else:
            ok_c1 = False
        if cand and ok_c1:
            covered.append(r)

    elapsed = time.perf_counter() - t0
    c1_label = "all primes" if args.all_c1 else "candidates + known near-misses"
    print(f"  (C1) CyclotomicTest failures ({c1_label}): {c1_fails}")
    print(f"  (C3) Wieferich primes in [7, {hi}]:        {wieferich_primes}")
    print(f"  (C5) Delta(r) == 0 among r == +-2 mod 5:   {delta_zeros_pm2}")
    print(f"  Covered primes in [7, {hi}]:               {len(covered)}")
    print(f"    < 59  ({sum(1 for r in covered if r < 59)}):  {[r for r in covered if r < 59]}")
    print(f"    >= 59 ({sum(1 for r in covered if r >= 59)}): first 8 = {[r for r in covered if r >= 59][:8]}, last = {covered[-1] if covered else None}")

    if args.hi == 10000:
        lean_file = Path(__file__).resolve().parent.parent / "Covered372.lean"
        lean_list = parse_covered372(lean_file)
        assert covered == lean_list, (
            f"Mismatch with Covered372.lean! len(covered)={len(covered)}, len(lean_list)={len(lean_list)}"
        )
        assert len(covered) == 372
        assert c1_fails == [941, 1093, 3511]
        assert wieferich_primes == [1093, 3511]
        assert delta_zeros_pm2 == []
        print("  [PASS] Exact element-for-element match with Covered372.lean (372 primes).")

    print(f"Completed in {elapsed:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
