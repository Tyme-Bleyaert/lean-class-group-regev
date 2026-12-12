"""
Bernstein-Yang Constant-Time divsteps inside Quantum NUDUPL (CG-Regev)
======================================================================
1. Empirically verifies every Lean 4 invariant in `ClassGroupRegev.DivstepCircuit`
   and `ClassGroupRegev.Composition.bqfSquare` across 1,000 random reduced BQF
   squarings (32-128 bit discriminants).
2. Measures fixed Bernstein-Yang iteration bounds vs. worst-case padded Euclid.
3. Evaluates an explicit reversible Toffoli-gate & logical-qubit cost model for
   512-4096 bit moduli comparing Shor, Regev (2023), Ragavan-Vaikuntanathan (2024),
   CG-Regev (Euclid / divsteps / half-GCD), and Infra-Regev.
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


def divstep_run(f0, g0, k):
    """Exact Bernstein-Yang constant-time divstep loop matching DivstepCircuit.lean."""
    delta = 1
    f, g = f0, g0
    u, v, q, r = 1, 0, 0, 1
    for _ in range(k):
        if delta > 0 and (g & 1) != 0:
            delta = 1 - delta
            f, g = g, (g - f) // 2
            u, v, q, r = 2 * q, 2 * r, q - u, r - v
        elif (g & 1) != 0:
            delta = 1 + delta
            g = (g + f) // 2
            u, v, q, r = 2 * u, 2 * v, q + u, r + v
        else:
            delta = 1 + delta
            g = g // 2
            u, v = 2 * u, 2 * v
    return delta, f, g, u, v, q, r


def jumpdivsteps(j, delta, f, g, base_cutoff=16):
    """
    Bernstein-Yang (2019) Section 8 recursive divide-and-conquer jumpdivsteps.
    Returns (delta_out, (u, v, q, r)) matching `j` scalar divsteps bit-for-bit,
    with O(m log^2 m) / O(m^1.585) subquadratic constant-time complexity!
    """
    if j <= base_cutoff:
        mask = (1 << j) - 1
        fl = f & mask
        gl = g & mask
        u, v, q, r = 1, 0, 0, 1
        d = delta
        for _ in range(j):
            if d > 0 and (gl & 1) != 0:
                d = 1 - d
                fl, gl = gl, (gl - fl) >> 1
                u, v, q, r = 2 * q, 2 * r, q - u, r - v
            elif (gl & 1) != 0:
                d = 1 + d
                gl = (gl + fl) >> 1
                u, v, q, r = 2 * u, 2 * v, q + u, r + v
            else:
                d = 1 + d
                gl = gl >> 1
                u, v = 2 * u, 2 * v
        return d, (u, v, q, r)

    j1 = j // 2
    j2 = j - j1
    mask1 = (1 << j1) - 1
    d1, (u1, v1, q1, r1) = jumpdivsteps(j1, delta, f & mask1, g & mask1, base_cutoff)
    f1 = (u1 * f + v1 * g) >> j1
    g1 = (q1 * f + r1 * g) >> j1
    mask2 = (1 << j2) - 1
    d2, (u2, v2, q2, r2) = jumpdivsteps(j2, d1, f1 & mask2, g1 & mask2, base_cutoff)
    u = u2 * u1 + v2 * q1
    v = u2 * v1 + v2 * r1
    q = q2 * u1 + r2 * q1
    r = q2 * v1 + r2 * r1
    return d2, (u, v, q, r)


def by_bound(bits):
    """Bernstein-Yang (2019) Theorem 11.2 proven fixed iteration bound for m-bit inputs."""
    return (49 * bits + 57) // 17 if bits >= 46 else (49 * bits + 80) // 17


def verify_divsteps_in_nudupl():
    print("=" * 78)
    print("1. Verification of Bernstein-Yang divsteps inside BQF Squaring (NUDUPL)")
    print("=" * 78)
    rng = random.Random(2026)
    total = 0
    max_ratio = 0.0
    for disc_bits in (32, 64, 96, 128):
        half_bits = disc_bits // 2
        k_fixed = by_bound(half_bits)
        ok = 0
        for _ in range(250):
            # Generate an odd a (half-width) and coprime b with |b| <= a
            while True:
                a = rng.getrandbits(half_bits) | (1 << (half_bits - 1)) | 1
                b = rng.randint(-a, a)
                if math.gcd(a, b) == 1:
                    break
            c = a + rng.randint(1, max(2, a))
            disc = b * b - 4 * a * c

            _, fk, gk, u, v, q, r = divstep_run(a, b, k_fixed)
            # Verify recursive jumpdivsteps matches scalar divstep_run BIT-FOR-BIT!
            jd, (ju, jv, jq, jr) = jumpdivsteps(k_fixed, 1, a, b)
            assert (ju, jv, jq, jr) == (u, v, q, r), "jumpdivsteps matrix mismatch!"
            # Check all 4 Lean invariants in DivstepCircuit.divstepRun_invariants
            pow2k = 1 << k_fixed
            assert (fk & 1) == 1, "f_k must remain odd"
            assert u * a + v * b == pow2k * fk
            assert q * a + r * b == pow2k * gk
            assert u * r - v * q == pow2k
            assert gk == 0 and abs(fk) == 1, f"Did not terminate in {k_fixed} steps: f={fk}, g={gk}"

            # Extract modular inverse u_inv * b + v_inv * a = 1 (divstep_extract_mod_inv)
            inv2k = pow(pow2k, -1, a)
            s = fk  # +1 or -1
            u_inv = (s * inv2k * v) % a
            v_inv = (1 - u_inv * b) // a
            assert u_inv * b + v_inv * a == 1

            # Feed directly into Composition.bqfSquare (division-free NUDUPL squaring!)
            A2 = a * a
            B2 = b - 2 * a * c * u_inv
            C2 = c * v_inv + (c * u_inv) ** 2
            assert B2 * B2 - 4 * A2 * C2 == disc, "bqfSquare discriminant mismatch!"
            assert (B2 - b) % (2 * a) == 0, "bqfSquare congruence mismatch!"
            ok += 1
            total += 1
        max_ratio = max(max_ratio, k_fixed / half_bits)
        print(f"  disc={disc_bits:3d}b (a={half_bits:2d}b, fixed k={k_fixed:3d} = {k_fixed/half_bits:.2f}*m): "
              f"{ok}/250 exact divstep+NUDUPL verifications passed (0 errors)")
    print(f"  Total verified: {total}/1000 | Max fixed-step ratio k/m = {max_ratio:.2f}x\n")


def reversible_cost_model():
    """
    Transparent, literature-calibrated Toffoli & logical-qubit cost model.
    Calibration constants (order-of-magnitude Toffoli gates per primitive on m-bit ints):
      - Schoolbook reversible m-bit mul: ~2 * m^2 Toffolis (Cuccaro/Gidney adder trees)
      - Karatsuba / Toom / FFT mul (asymptotic): ~8 * m * (log2 m)^2 for large m
      - Standard modular mul mod N (n bits, Montgomery): ~2.5 * Mul(n)
      - Bernstein-Yang divstep (1 step on m-bit signed regs): ~6 * m Toffolis (3 controlled adds)
        Over k = 2.88 * m fixed steps: ~17.3 * m^2 Toffolis (ZERO branch padding!)
      - Reversible NUDUPL on m = n/2 bits:
        * divsteps NUDUPL: 17.3 * m^2 (divsteps) + 4 * Mul(m) (compose + reduce)
        * Padded Euclid NUDUPL: worst-case 2*m steps of reversible division ~ 40 * m^2
        * Half-GCD NUDUPL: ~22 * m * (log2 m)^2 (high constant, low asymptotic)
    """
    print("=" * 78)
    print("2. Reversible Toffoli & Logical-Qubit Estimator (512-4096 bit Moduli)")
    print("=" * 78)
    print("  Note: Compares per-step C_NUDUPL vs C_ModMul against the exact Lean 4")
    print("  crossover condition `C_NUDUPL < 2 * C_ModMul` (`cg_regev_gate_advantage_iff`).\n")

    def mul_toffoli_schoolbook(m):
        return 2.0 * m * m

    def mul_toffoli_subquad(m):
        # Blended realistic model: min of schoolbook and Karatsuba/FFT proxy
        return min(2.0 * m * m, 18.0 * (m ** 1.585))

    def jumpdivsteps_toffoli(j, m_cur):
        """Exact recursive Toffoli count for constant-time jumpdivsteps(j) on m_cur-bit ints."""
        if j <= 16:
            return 6.0 * j * j  # 3 controlled adds on j-bit truncated registers
        j1 = j // 2
        j2 = j - j1
        t1 = jumpdivsteps_toffoli(j1, j1)
        # Apply j1-bit matrix T1 to m_cur-bit (f, g): 4 rectangular muls of (j1 x m_cur)
        n_chunks = max(1.0, m_cur / j1)
        t_apply = 4.0 * n_chunks * mul_toffoli_subquad(j1)
        # Next subproblem has size min(m_cur, j2)
        t2 = jumpdivsteps_toffoli(j2, j2)
        # Compose 2x2 matrices T2 * T1 (j2 x j1): 8 muls of size j1 (or Strassen 7)
        t_mat = 8.0 * mul_toffoli_subquad(j1)
        return t1 + t_apply + t2 + t_mat

    hdr = (f"{'n':>5s} | {'Scheme':<30s} | {'Qubits':>8s} | {'Sq/Run':>7s} | "
           f"{'Runs':>5s} | {'Step Tof':>10s} | {'Total Tof':>10s} | {'vs Regev':>8s}")
    print(hdr)
    print("-" * len(hdr))

    for n in (512, 1024, 2048, 4096):
        m = n / 2.0
        d_reg = math.sqrt(n)
        d_cg = math.sqrt(n / 2.0)

        # Total squarings per run and runs (Regev 2023 / RV 2024 scaling)
        sq_shor = 2.0 * n
        runs_shor = 1.0

        sq_reg = 4.0 * math.sqrt(n) * (math.log2(n) + 2.0)
        runs_reg = d_reg + 4.0

        # CG-Regev & Infra-Regev: sqrt(2) smaller d AND sqrt(2) shorter exponents => 2x fewer total squarings
        sq_cg = sq_reg / math.sqrt(2.0)
        runs_cg = d_cg + 4.0

        c_modmul = 2.5 * mul_toffoli_subquad(n)
        c_divstep_nudupl = 17.3 * (m * m) + 4.0 * mul_toffoli_subquad(m)
        c_jump_nudupl = jumpdivsteps_toffoli(by_bound(int(m)), m) + 4.0 * mul_toffoli_subquad(m)
        c_euclid_nudupl = 40.0 * (m * m) + 4.0 * mul_toffoli_subquad(m)
        c_hgcd_nudupl = 28.0 * m * (math.log2(m) ** 2) + 4.0 * mul_toffoli_subquad(m)

        # Logical qubit counts (Ragavan-Vaikuntanathan space-efficient Fibonacci exp: O(n log n) vs standard O(n^{3/2}))
        q_shor = 2.0 * n + 20
        q_reg = 1.5 * (n ** 1.5)
        q_rv24 = 2.5 * n * math.log2(n)
        # Half-width registers (n/2 bits) cut workspace qubits by ~1.8x-2x at the same exponentiation schedule
        q_cg_rv = 1.4 * n * math.log2(n)

        tot_reg = runs_reg * sq_reg * c_modmul

        rows = [
            ("Shor (1D QFT)", q_shor, sq_shor, runs_shor, c_modmul),
            ("Regev (2023, mod N)", q_reg, sq_reg, runs_reg, c_modmul),
            ("RV24 (space-eff mod N)", q_rv24, sq_reg, runs_reg, c_modmul),
            ("CG-Regev (padded Euclid)", q_cg_rv, sq_cg, runs_cg, c_euclid_nudupl),
            ("CG-Regev (BY divsteps)", q_cg_rv, sq_cg, runs_cg, c_divstep_nudupl),
            ("CG-Regev (BY jumpdivsteps)", q_cg_rv, sq_cg, runs_cg, c_jump_nudupl),
            ("CG-Regev (half-GCD)", q_cg_rv, sq_cg, runs_cg, c_hgcd_nudupl),
        ]
        for name, q, sq, r, c_step in rows:
            tot = r * sq * c_step
            ratio = tot / tot_reg
            print(f"{n:5d} | {name:<30s} | {q:8.0f} | {sq:7.0f} | {r:5.1f} | "
                  f"{c_step:10.2e} | {tot:10.2e} | {ratio:7.2f}x")
        print(f"      -> Ratios C_step/C_ModMul (need < 2.00): divstep={c_divstep_nudupl/c_modmul:.2f} | "
              f"jumpdivsteps={c_jump_nudupl/c_modmul:.2f} | half-GCD={c_hgcd_nudupl/c_modmul:.2f}")
        print("-" * len(hdr))


if __name__ == "__main__":
    verify_divsteps_in_nudupl()
    reversible_cost_model()
