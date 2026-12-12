"""
Systematic 500-Semiprime Audit of Infra-Regev & the Real-Quadratic h(N) > 1 / Odd-Period Failure Mode
=====================================================================================================
Tests 250 semiprimes with N = 1 (mod 4) and 250 semiprimes with N = 3 (mod 4):
  1. Walks the principal continued-fraction cycle of sqrt(N) to its exact palindromic midpoint.
  2. Classifies every case into:
     - Direct even-period split (central Q_mid gives non-trivial factor of N)
     - Odd-period sum-of-squares (P^2 + Q^2 = N, NOT a direct divisor!)
     - Trivial principal-cycle ambiguous form (Q_mid in {1, 2, N} — h(N) > 1 or trivial 2-split!)
  3. Verifies recovery of EVERY missed case via:
     - Multiplier twist D = k*N (k in {2, 3, 5, 7, 11}) — shifting out of the trivial principal class
     - Euler two-squares combination (`euler_two_squares_splits`) for odd-period N = 1 (mod 4)
"""

import math
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def gen_prime(bits, rng):
    while True:
        x = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
        if is_prime(x):
            return x


def cf_midpoint(D, max_steps=50000):
    """
    Walk the principal continued-fraction cycle of sqrt(D) until its palindromic center.
    Returns:
      ("even", P, Q, steps)  when P_next == P (2*P = b*Q -> Q | 4*D)
      ("odd",  P, Q, steps)  when Q_next == Q (P^2 + Q^2 = D)
      ("timeout", 0, 0, max_steps)
    """
    sD = math.isqrt(D)
    if sD * sD == D:
        return ("square", sD, 0, 0)
    P, Q_prev, Q = sD, 1, D - sD * sD
    for step in range(1, max_steps + 1):
        if Q == Q_prev:
            # Odd palindromic center: P^2 + Q^2 = D
            assert P * P + Q * Q == D
            return ("odd", P, Q, step)
        b = (sD + P) // Q
        P_next = b * Q - P
        Q_next = Q_prev + b * (P - P_next)
        if P_next == P:
            # Even palindromic center: 2*P = b*Q => Q | 4*D
            assert 2 * P == b * Q and (4 * D) % Q == 0
            return ("even", P, Q, step)
        P, Q_prev, Q = P_next, Q, Q_next
    return ("timeout", 0, 0, max_steps)


def extract_factor_from_Q(Q, N):
    if Q <= 1:
        return 1
    for cand in (Q, Q // 2 if Q % 2 == 0 else Q):
        g = math.gcd(cand, N)
        if 1 < g < N:
            return g
    return 1


def euler_split(p1, q1, p2, q2, N):
    """Implements InfraRegev.euler_two_squares_splits."""
    for expr in (abs(p1 * q2 - p2 * q1), abs(p1 * q2 + p2 * q1)):
        g = math.gcd(expr, N)
        if 1 < g < N:
            return g
    return 1


def run_audit():
    print("=" * 78)
    print("500-Semiprime Audit of Infra-Regev Principal-Cycle & h(N) > 1 / Odd-Period Modes")
    print("=" * 78)
    rng = random.Random(2026)

    for residue in (1, 3):
        count = 0
        direct_even_split = 0
        odd_sum_sq_miss = 0
        trivial_even_miss = 0
        recovered_by_twist = 0
        euler_verified = 0

        while count < 250:
            p = gen_prime(12, rng)
            q = gen_prime(12, rng)
            if p == q:
                continue
            N = p * q
            if (N & 3) != residue:
                continue
            count += 1

            kind, P, Q, _ = cf_midpoint(N)
            if kind == "even":
                f = extract_factor_from_Q(Q, N)
                if 1 < f < N:
                    direct_even_split += 1
                    continue
                else:
                    trivial_even_miss += 1
            elif kind == "odd":
                odd_sum_sq_miss += 1
                # Check if we can also verify Euler two-squares on N = p*q with p=q=1 mod 4
                if (p & 3) == 1 and (q & 3) == 1:
                    # Find second distinct representation to test Euler theorem directly
                    for a in range(1, math.isqrt(N) + 1):
                        rem = N - a * a
                        b = math.isqrt(rem)
                        if b * b == rem and {a, b} != {P, Q}:
                            fe = euler_split(P, Q, a, b, N)
                            assert 1 < fe < N and N % fe == 0
                            euler_verified += 1
                            break

            # Missed by principal cycle of sqrt(N): recover via small multiplier twist D = k*N!
            recovered = False
            for k in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
                if N % k == 0:
                    continue
                tk, _, tQ, _ = cf_midpoint(k * N)
                if tk == "even":
                    f = extract_factor_from_Q(tQ, N)
                    if 1 < f < N:
                        recovered = True
                        break
            if recovered:
                recovered_by_twist += 1

        missed = odd_sum_sq_miss + trivial_even_miss
        print(f"\n  N = {residue} (mod 4) [250 random 24-bit semiprimes]:")
        print(f"    Principal cycle direct split (even center, non-trivial Q) : {direct_even_split:3d}/250 ({100*direct_even_split/250:5.1f}%)")
        print(f"    Principal cycle odd-period miss (P^2 + Q^2 = N, no div)   : {odd_sum_sq_miss:3d}/250 ({100*odd_sum_sq_miss/250:5.1f}%)")
        print(f"    Principal cycle trivial-center miss (h(N)>1 or Q in {{1,2}}): {trivial_even_miss:3d}/250 ({100*trivial_even_miss/250:5.1f}%)")
        if residue == 1:
            print(f"    Euler two-squares theorem verified on odd-period cases    : {euler_verified:3d}/{odd_sum_sq_miss}")
        print(f"    Missed cases recovered via small multiplier twist k*N     : {recovered_by_twist:3d}/{missed} "
              f"(combined recall = {direct_even_split + recovered_by_twist}/250)")


if __name__ == "__main__":
    run_audit()
