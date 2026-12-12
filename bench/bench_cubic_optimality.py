#!/usr/bin/env python3
"""
Pure Cubic Field Q(N^(1/3)) Unit Splitting & Degree-2 Optimality Benchmark
(lean-class-group-regev)

Demonstrates two complementary facts formalized in ClassGroupRegev/InfraRegev.lean:
  1. Norm-1 units x + y*N^(1/3) + z*N^(2/3) in Q(N^(1/3)) satisfy x^3 == 1 (mod N)
     and split semiprimes N directly via gcd(x - 1, N) whenever p == 1 (mod 3) and
     q != 1 (mod 3) (non-trivial cube root of unity mod p, trivial mod q).
  2. However, |Delta(Q(N^(1/3)))| = 3 N^2 or 27 N^2 forces h*R ~ Theta(N), strictly
     losing to quadratic fields Q(sqrt(+-N)) whose h*R ~ Theta(sqrt(N)) is the
     unique minimum among all pure radical fields Q(N^(1/d)) (d >= 2).
"""

import math


def find_small_cubic_unit(N, max_z=80):
    """Search for a small non-trivial norm-1 unit x^3 + N*y^3 + N^2*z^3 - 3*N*x*y*z = 1."""
    cN = N ** (1.0 / 3.0)
    cN2 = cN * cN
    for z in range(1, max_z + 1):
        y_approx = round(z * cN)
        for y in range(max(1, y_approx - 2), y_approx + 3):
            x_approx = round(z * cN2)
            for x in range(max(1, x_approx - 3), x_approx + 4):
                norm = x**3 + N * (y**3) + (N**2) * (z**3) - 3 * N * x * y * z
                if norm == 1:
                    return (x, y, z)
    return None


def main():
    print("=" * 84)
    print("Pure Cubic Field Q(N^(1/3)) Unit Splitting & Degree-2 Optimality Audit")
    print("=" * 84)
    semiprimes = [6, 10, 14, 15, 21, 22, 26, 33, 34, 35, 38, 39, 46, 51, 55, 57, 58, 65, 91]
    found = 0
    splits = 0
    for N in semiprimes:
        unit = find_small_cubic_unit(N, max_z=80)
        if unit is None:
            continue
        found += 1
        x, y, z = unit
        assert (x**3) % N == 1, f"Norm-1 unit failed x^3 == 1 (mod {N})"
        g = math.gcd(x - 1, N)
        is_split = 1 < g < N
        if is_split:
            splits += 1
        cN = N ** (1.0 / 3.0)
        reg = math.log(x + y * cN + z * cN * cN)
        # Dedekind discriminant: -3 N^2 if N == +-1 (mod 9), else -27 N^2
        disc_coeff = 3 if (N % 9 in (1, 8)) else 27
        sqrt_disc_cubic = math.sqrt(disc_coeff) * N
        sqrt_disc_quad = math.sqrt(N)
        tag = "SPLITS!" if is_split else "trivial"
        print(
            f"  N={N:2d}: unit=({x:3d}, {y:3d}, {z:2d}) | x^3=1 mod N | "
            f"gcd(x-1,N)={g:2d} ({tag:7s}) | R={reg:5.2f} | "
            f"sqrt|Delta_3|={sqrt_disc_cubic:6.1f} vs sqrt(N)={sqrt_disc_quad:4.1f}"
        )

    print(f"\n  Units found: {found} | Direct splits via gcd(x-1, N): {splits}/{found}")
    print("\n  Radical-field scale sqrt(|Delta(Q(N^(1/d)))|) = Theta(N^((d-1)/2)) for 2048-bit N:")
    for d in (2, 3, 4, 5):
        exp_bits = 2048 * (d - 1) // 2
        note = "  <-- UNIQUE MINIMUM (CG-Regev / Infra-Regev)" if d == 2 else ""
        print(f"    degree d={d}: group scale ~ 2^{exp_bits:4d} (N^({d-1}/2)){note}")


if __name__ == "__main__":
    main()
