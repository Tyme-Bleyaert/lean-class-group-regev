# lean-class-group-regev

"I tested 25 wild ideas about prime numbers, proved why they fail in Lean 4, and stumbled onto a neat quantum variant along the way."

This repository contains a Lean 4 and Mathlib formalization and benchmark suite for **Class-Group Regev (`CG-Regev`)** and **Real-Quadratic Infrastructure Regev (`Infra-Regev`)**, combining Regev's (2023) multi-dimensional quantum lattice factoring framework with the imaginary quadratic class group `Cl(-4N)`, Shanks' real-quadratic infrastructure in `ℚ(√N)`, and constant-time Bernstein–Yang `divstep` arithmetic for reversible `NUDUPL` circuits.

Author: Tyme Bleyaert. Licensed under the [Apache License 2.0](LICENSE).

Proof drafting and Lean 4 implementation were developed with AI assistance. All 79 public declarations are machine-checked by Lean 4 with zero sorrys and standard axioms only.

## Formalized Results

### `ClassGroupRegev/Core.lean` (25 declarations)

- **Half-Width Reduced Form Bounds** (`reduced_a_sq_le_neg_disc`, `reduced_half_width_bound`, `reduced_b_sq_le_half_width`): Every reduced positive-definite binary quadratic form `(a, b, c)` of discriminant `-4N` satisfies `3 a² ≤ 4N` and `3 b² ≤ 4N`, keeping stored coordinates within `n/2 + 1` bits.
- **Complete Gauss Ambiguous-Form Splitting** (`ambiguous_case_b_zero`, `ambiguous_case_b_eq_a`, `ambiguous_case_a_eq_c`, `gauss_ambiguous_splitting`, `split_prime_ideal_disc`): Proves all three cases of Gauss's theorem extracting an explicit factorization `u · v = N` from a reduced ambiguous form of discriminant `-4N`.
- **Relation Lattice & 2-Torsion Half-Product** (`cgEval_add`, `cgEval_sq_eq`, `cgRelationKernel`, `cgSquaredKernel`, `cgRelationKernel_le_cgSquaredKernel`, `cg_regev_half_product_order_two`): Every vector `z ∈ L₂ \ L₀` produces a non-trivial 2-torsion half-product `a = ∏ gᵢ^zᵢ` (`a² = 1`).
- **1D QFT Orthogonality & Square-Root Scaling** (`qft_geometric_orthogonality_div`, `qft_geometric_orthogonality_ndiv`, `cg_regev_minkowski_sqrt_advantage`, `cg_regev_optimal_dim_scaling`): Exact discrete Fourier interference over `ℂ`, Minkowski square-root determinant shrinkage (`det_CG^(1/d) ≤ √(det_Regev^(1/d))`), and `2×` balanced dimension-squaring halving (`d = √(n/2)` vs `d = √n`).

### `ClassGroupRegev/Composition.lean` (17 declarations)

- **`SL₂(ℤ)` Equivalence & Gauss Reduction** (`bqfTransform_disc`, `bqfNormalize_disc`, `bqfNormalize_exists_abs_le`, `bqfSwap_disc`, `bqfSwap_strict_decrease`): Proves unimodular discriminant invariance, existence of the centered shear `|b'| ≤ a`, and strict descent of `a` under inversion.
- **Concrete Dirichlet Squaring (`NUDUPL`) & Composition** (`bqfSquare`, `bqfSquare_disc`, `bqfSquare_b_modEq`, `bqfCompose_dvd`, `bqfCompose`, `bqfCompose_disc`): Explicit division-free squaring formula `(a², b - 2acu, cv + (cu)²)` for `u b + v a = 1`, plus exact divisibility and discriminant invariance for Dirichlet composition of coprime forms.
- **Semiprime Genus Splitting Probability** (`semiprime_nontrivial_ambiguous_form`, `splitting_prob_ge_half`, `k_runs_failure_prob_le`): Proves every composite `N = p q` (`1 < p < q`) admits a non-trivial reduced ambiguous form `(p, 0, q)` in `Cl(-4N)`, bounding per-run non-trivial splitting probability by `≥ 1/2` (`≤ (1/2)^k` failure over `k` runs).

### `ClassGroupRegev/QuantumLattice.lean` (9 declarations)

- **`d`-Dimensional QFT Orthogonality** (`qftSum`, `qftSum_eq_prod`, `qft_multidim_orthogonality_div`, `qft_multidim_orthogonality_ndiv`): Tensor factorization of the `d`-register QFT over `(ℤ / M ℤ)^d`, yielding `M^d` on `M · ℤ^d` and `0` off `M · ℤ^d`.
- **Phase-Drift Fidelity Bound** (`norm_exp_I_sub_one_le`, `qft_weighted_phase_drift_le`, `infra_qft_cumulative_drift_le`): Proves `‖exp(i θ) - 1‖ ≤ |θ|` and links `T`-step `Infra-Regev` giant-step composition drift `|ε_t| ≤ δ` directly to total QFT amplitude error `≤ T · δ`.
- **Dual-Lattice Rounding Soundness** (`dual_lattice_inner_error_lt_half`, `unique_int_of_abs_sub_lt_half`): Proves that noisy dual samples with `L∞` error `ε` and `‖z‖₁ · ε < 1/2` uniquely determine exact integer relations via nearest-integer rounding.

### `ClassGroupRegev/DivstepCircuit.lean` (18 declarations)

- **Bernstein–Yang Constant-Time `divstep` Invariants** (`DivstepState`, `divstep`, `divstepRun`, `divstep_preserves_f_odd`, `divstep_step_bezout`, `divstep_step_det`, `divstepRun_invariants`, `divstep_preserves_odd_dvd`, `divstepRun_preserves_odd_dvd`, `divstep_extract_mod_inv`): Proves parity preservation, exact `2^k`-scaled Bézout identities, `det = 2^k`, odd-divisor preservation, and fixed-iteration modular inverse extraction for branch-free reversible `NUDUPL`.
- **Recursive `jumpdivsteps` Block Composition & `2^j`-Locality** (`divstepRunFrom`, `divstepRunFrom_invariants`, `jumpdivsteps_matrix_compose`, `divstep_step_mod_pow_two_locality`, `divstepRunFrom_mod_pow_two_locality`, `jumpdivsteps_truncation_sound`): Proves that composing two consecutive transition matrices multiplies the `2^j`-scaled Bézout invariants cleanly, and that the transition matrix and final `δ` of `j` divsteps depend only on `(δ, f₀ mod 2^j, g₀ mod 2^j)`, justifying `jumpdivsteps`' `j`-bit truncation.
- **Reversible Gate Crossover** (`cg_regev_gate_advantage_iff`): Proves that `CG-Regev`'s `2×` squaring reduction beats mod-`N` Regev in total Toffolis if and only if `C_NUDUPL < 2 · C_ModMul`.

### `ClassGroupRegev/InfraRegev.lean` (10 declarations)

- **Continued-Fraction & Palindromic Center Splitting** (`real_cf_step_disc_invariant`, `real_quad_palindromic_even_center_splits`, `real_quad_palindromic_odd_center_sum_sq`, `infra_drift_linear_bound`): Proves the continued-fraction discriminant invariant `P² + Q_prev Q = N`, even-center divisibility `Q ∣ 4N`, odd-center two-squares identity `P² + Q² = N`, and linear drift accumulation.
- **Odd-Period Euler Two-Squares & `h(N) > 1` Splitting** (`euler_two_squares_identity`, `euler_two_squares_splits`, `real_quad_ambiguous_form_splits`): Resolves odd-period `N ≡ 1 (mod 4)` centers by combining two representations `P₁² + Q₁² = P₂² + Q₂² = N`, and proves `a ∣ 4N` for general (including non-principal) ambiguous indefinite forms.
- **Pure Cubic Field `ℚ(∛N)` Splitting & Degree-2 Optimality** (`cubic_norm_unit_cube_modEq`, `cubic_unit_gcd_splits`, `degree_two_discriminant_optimality`): Proves norm-1 cubic units satisfy `x³ ≡ 1 [ZMOD N]` and split `N` via `gcd(|x - 1|, N)`, while proving `N^(1/2) < N^((d - 1)/2)` for all `d ≥ 3` — establishing that degree-2 quadratic fields uniquely minimize the pure-radical infrastructure group scale.

## Quantum Circuit Tradeoff Summary

Mod-`N` Regev, `CG-Regev`, and `Infra-Regev` all achieve `Õ(n^(3/2))` asymptotic gate complexity. Replacing variable-iteration Euclid inside quantum `NUDUPL` with fixed-iteration Bernstein–Yang `divsteps` eliminates branch padding and reduces `NUDUPL` Toffolis by `~2×` vs. padded Euclid (`0.96×` of mod-`N` Regev at `512` bits), though `O(m²)` `divsteps` eventually loses to subquadratic modular multiplication at `1024–4096` bits (`1.17×–1.83×`). Recursive `jumpdivsteps` is bit-for-bit exact (`1000/1000` verified), but its `~12 Mul(0.72 n)` constant factor makes it `3×–4×` more expensive than scalar `divsteps` below `~10,000` bits (`4.37×–5.21×` of mod-`N` Regev at `512–4096` bits); only FFT-level reversible half-GCD achieves the `0.56×–0.42×` Toffoli advantage (`~1.8×` fewer logical qubits than Ragavan–Vaikuntanathan `RV24` in the cost model).

## Scope & Unformalized Assumptions

- **Abstract `CommGroup` vs. concrete `BQF`s:** `Core.lean` models `Cl(-4N)` abstractly as a `[CommGroup G]` for the relation lattice `L₂`, while `Composition.lean` proves concrete `BQF` reduction, squaring, composition, and splitting invariants separately. A formal quotient `CommGroup` instance (proving associativity of Dirichlet composition up to `SL₂(ℤ)` equivalence) is not constructed, and `Core.lean`'s `BQF.isReduced` omits the canonical boundary tie-break (`|b| = a ∨ a = c → 0 ≤ b`).
- **Bernstein–Yang termination bound:** `DivstepCircuit.lean` proves exact `2^k`-Bézout invariants, odd-divisor preservation, `jumpdivsteps` block composition, `2^j`-locality, and modular inverse extraction *assuming* termination (`f_k = ±1`). The Bernstein–Yang (2019) worst-case step bound `k = ⌊(49 m + 57) / 17⌋` is verified empirically (`1000/1000`), not proved in Lean.
- **Heuristics & circuit model:** Regev's number-theoretic generating-lattice heuristic is not formally proved, and the `512–4096` bit Toffoli/qubit comparisons come from an analytical cost model in `bench/bench_divsteps_circuit.py` rather than a compiled fault-tolerant quantum circuit.

## Verification

The library targets `leanprover/lean4:v4.37.0-rc2` with Mathlib `v4.37.0-rc2`. Every public declaration depends only on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`, custom axioms, or `native_decide`.

## Building

```bash
lake exe cache get
lake build ClassGroupRegev
```

## Benchmarks

Standalone Python simulators, LLL pipelines, and circuit audits (stdlib only) live in `bench/`:

- `bench/test_cg_regev_end2end.py`: End-to-end `d`-dimensional (`d = 4, 6`) noisy QFT dual sampling → `LLL` relation recovery → concrete `Cl(-4N)` `BQF` composition → Gauss splitting (`28/28` factored, `2.17×–2.35×` smaller `log₂ det(L₂)` vs. mod-`N` Regev).
- `bench/bench_divsteps_circuit.py`: Verifies scalar Bernstein–Yang `divsteps` inside `bqfSquare` and bit-for-bit equivalence with recursive `jumpdivsteps` (`1000/1000` passed across `32–128` bit discriminants) and runs the `512–4096` bit Toffoli and logical-qubit estimator.
- `bench/audit_infra_class_number.py`: 500-semiprime audit of `Infra-Regev` (`250` each for `N ≡ 1, 3 mod 4`) quantifying the `~33%` single-cycle miss rate (`34.4%` odd-period `P² + Q² = N` for `N ≡ 1 mod 4`, `86/86` Euler-split verified; `32.4%` trivial-center/`h(N) > 1` misses for `N ≡ 3 mod 4`, `81/81` recovered via small multiplier twists `kN`).
- `bench/test_cg_regev_quantum.py`: Exact complex-amplitude 2D QFT Born-rule simulator (`10/10` factored), head-to-head lattice-determinant comparison, and `512–4096` bit scaling audit.
- `bench/test_infra_regev.py`: Real-quadratic infrastructure 2D Gaussian QFT drift tolerance and palindromic splitting test.
- `bench/bench_cubic_optimality.py`: Pure cubic field `ℚ(∛N)` norm-1 unit splitting (`3/8` direct splits on small semiprimes) and degree-2 discriminant optimality scaling audit.

## License

Copyright (c) 2026 Tyme Bleyaert. Released under the [Apache License 2.0](LICENSE).
