/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import ClassGroupRegev.Core
import ClassGroupRegev.InfraRegev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Multi-Dimensional QFT Orthogonality, Phase-Drift Fidelity, and Dual-Lattice Rounding

This module upgrades the 1D Fourier orthogonality in `ClassGroupRegev.Core` to the full
`d`-dimensional Regev quantum Fourier transform, connects real-quadratic infrastructure
drift to QFT amplitude perturbation, and proves classical dual-lattice rounding soundness:

1. **`d`-Dimensional QFT Dual-Lattice Orthogonality** (`qftSum`, `qftSum_eq_prod`,
   `qft_multidim_orthogonality_div`, `qft_multidim_orthogonality_ndiv`):
   Proves tensor factorization of the `d`-register discrete Fourier transform over
   `(ℤ / M ℤ)^d`, exact constructive interference `= M^d` on `M · ℤ^d`, and exact
   destructive cancellation `= 0` off `M · ℤ^d`.
2. **Unit-Circle Phase Perturbation & Infrastructure Drift Fidelity**
   (`norm_exp_I_sub_one_le`, `qft_weighted_phase_drift_le`,
   `infra_qft_cumulative_drift_le`):
   Proves `‖exp(i θ) - 1‖ ≤ |θ|`, bounds weighted QFT amplitude error under arbitrary
   per-state phase drift `|ε_j| ≤ Δ`, and links `T`-step `Infra-Regev` composition drift
   to total QFT amplitude distortion `≤ T · δ`.
3. **Dual-Lattice Rounding Soundness** (`dual_lattice_inner_error_lt_half`,
   `unique_int_of_abs_sub_lt_half`):
   Proves that if a noisy dual vector `w` approximates `u` within `L∞` error `ε` and
   `∑ |z_i| · ε < 1/2`, then `⟨w, z⟩` lies strictly within `1/2` of the exact integer
   `⟨u, z⟩`, uniquely determining it under nearest-integer rounding.
-/

namespace ClassGroupRegev
namespace QuantumLattice

open scoped BigOperators
open Finset

/-! ### Section 1: `d`-Dimensional Discrete Quantum Fourier Transform -/

/-- The `d`-dimensional discrete Fourier sum over `j : Fin d → Fin M` at integer
frequency vector `k : Fin d → ℤ`. -/
noncomputable def qftSum (d M : ℕ) (k : Fin d → ℤ) : ℂ :=
  ∑ j : Fin d → Fin M,
    Complex.exp (2 * Real.pi * Complex.I *
      (∑ i : Fin d, (k i : ℂ) * ((j i : ℕ) : ℂ)) / (M : ℂ))

/-- **Tensor Factorization of the `d`-Dimensional QFT**:
`qftSum d M k` factors into the product of `d` independent 1D Fourier sums. -/
theorem qftSum_eq_prod (d M : ℕ) (k : Fin d → ℤ) :
    qftSum d M k =
      ∏ i : Fin d, ∑ j ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (j : ℂ) / (M : ℂ)) := by
  unfold qftSum
  have hterm : ∀ j : Fin d → Fin M,
      Complex.exp (2 * Real.pi * Complex.I *
        (∑ i : Fin d, (k i : ℂ) * ((j i : ℕ) : ℂ)) / (M : ℂ)) =
      ∏ i : Fin d,
        Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((j i : ℕ) : ℂ) / (M : ℂ)) := by
    intro j
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin M) =>
    Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * ((j : ℕ) : ℂ) / (M : ℂ)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (j : ℂ) / (M : ℂ))) M]

/-- **`d`-Dimensional Constructive QFT Interference**:
When every coordinate `k i` is divisible by `M` (`M > 0`), `qftSum d M k = M^d`. -/
theorem qft_multidim_orthogonality_div (d M : ℕ) (k : Fin d → ℤ) (hM : 0 < M)
    (hdiv : ∀ i : Fin d, (M : ℤ) ∣ k i) :
    qftSum d M k = (M : ℂ) ^ d := by
  rw [qftSum_eq_prod]
  have hcoord : ∀ i : Fin d,
      (∑ j ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (k i : ℂ) * (j : ℂ) / (M : ℂ))) = (M : ℂ) :=
    fun i => qft_geometric_orthogonality_div M (k i) hM (hdiv i)
  simp [hcoord]

/-- **`d`-Dimensional Destructive QFT Interference**:
If even a single coordinate `k i₀` is not divisible by `M` (`M > 0`), `qftSum d M k = 0`. -/
theorem qft_multidim_orthogonality_ndiv (d M : ℕ) (k : Fin d → ℤ) (hM : 0 < M)
    (hndiv : ∃ i : Fin d, ¬ ((M : ℤ) ∣ k i)) :
    qftSum d M k = 0 := by
  rw [qftSum_eq_prod]
  rcases hndiv with ⟨i₀, hi₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (qft_geometric_orthogonality_ndiv M (k i₀) hM hi₀)

/-! ### Section 2: Phase-Drift Fidelity Bound for `Infra-Regev` -/

/-- **Chord-vs-Arc Unit-Circle Bound**: for every real phase `θ : ℝ`,
`‖exp(i θ) - 1‖ ≤ |θ|`. -/
theorem norm_exp_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
    rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
    rw [Complex.sub_im, Complex.one_im, sub_zero, mul_comm, Complex.exp_ofReal_mul_I_im]
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 =
      (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
  have htrig : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hhalf : 2 * (θ / 2) = θ := by ring
      rw [hhalf] at h2
      have hpy := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 := Real.sin_two_mul (θ / 2)
      have hhalf : 2 * (θ / 2) = θ := by ring
      rw [hhalf] at h2
      exact h2
    have hpy := Real.sin_sq_add_cos_sq (θ / 2)
    rw [hcos, hsin]
    nlinarith
  have hsin_le : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
    have habs : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hnorm_sq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, htrig, sq_abs]
    nlinarith
  have hnn : 0 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := norm_nonneg _
  have habs_nn : 0 ≤ |θ| := abs_nonneg _
  nlinarith

/-- **Weighted QFT Amplitude Perturbation under Phase Drift**:
For any normalized state weights `w_j ≥ 0` (`∑ w_j = 1`), ideal phases `φ_j`, and
perturbation drifts `|ε_j| ≤ Δ`, the QFT amplitude error is bounded by `Δ`. -/
theorem qft_weighted_phase_drift_le {ι : Type*} (s : Finset ι)
    (w φ ε : ι → ℝ) (Δ : ℝ)
    (hw_nn : ∀ j ∈ s, 0 ≤ w j)
    (hw_sum : ∑ j ∈ s, w j = 1)
    (hε : ∀ j ∈ s, |ε j| ≤ Δ) :
    ‖(∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * ((φ j + ε j : ℝ) : ℂ))) -
      (∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * ((φ j : ℝ) : ℂ)))‖ ≤ Δ := by
  have hsub :
      (∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * ((φ j + ε j : ℝ) : ℂ))) -
        (∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * ((φ j : ℝ) : ℂ))) =
      ∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * ((φ j : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((ε j : ℝ) : ℂ)) - 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : Complex.exp (Complex.I * ((φ j + ε j : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((φ j : ℝ) : ℂ)) * Complex.exp (Complex.I * ((ε j : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring
  rw [hsub]
  calc ‖∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * ((φ j : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((ε j : ℝ) : ℂ)) - 1)‖
      ≤ ∑ j ∈ s, ‖(w j : ℂ) * Complex.exp (Complex.I * ((φ j : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * ((ε j : ℝ) : ℂ)) - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ s, w j * Δ := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn j hj)]
      have hunit : ‖Complex.exp (Complex.I * ((φ j : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm]
        exact Complex.norm_exp_ofReal_mul_I (φ j)
      rw [hunit, mul_one]
      have hdiff : ‖Complex.exp (Complex.I * ((ε j : ℝ) : ℂ)) - 1‖ ≤ Δ :=
        le_trans (norm_exp_I_sub_one_le (ε j)) (hε j hj)
      exact mul_le_mul_of_nonneg_left hdiff (hw_nn j hj)
    _ = (∑ j ∈ s, w j) * Δ := (Finset.sum_mul s w Δ).symm
    _ = Δ := by rw [hw_sum, one_mul]

/-- **`Infra-Regev` Cumulative Giant-Step Drift-to-Fidelity Theorem**:
If every basis state `j ∈ s` accumulates `T` giant-step drifts each bounded by `|stepErr j t| ≤ δ`,
the total QFT amplitude perturbation is bounded by `(T : ℝ) * δ`. -/
theorem infra_qft_cumulative_drift_le {ι : Type*} {T : ℕ} (s : Finset ι)
    (w φ : ι → ℝ) (stepErr : ι → Fin T → ℝ) (δ : ℝ)
    (hw_nn : ∀ j ∈ s, 0 ≤ w j)
    (hw_sum : ∑ j ∈ s, w j = 1)
    (hstep : ∀ j ∈ s, ∀ t : Fin T, |stepErr j t| ≤ δ) :
    ‖(∑ j ∈ s, (w j : ℂ) *
        Complex.exp (Complex.I * ((φ j + ∑ t : Fin T, stepErr j t : ℝ) : ℂ))) -
      (∑ j ∈ s, (w j : ℂ) * Complex.exp (Complex.I * ((φ j : ℝ) : ℂ)))‖ ≤ (T : ℝ) * δ :=
  qft_weighted_phase_drift_le s w φ (fun j => ∑ t : Fin T, stepErr j t) ((T : ℝ) * δ)
    hw_nn hw_sum (fun j hj => InfraRegev.infra_drift_linear_bound (stepErr j) δ (hstep j hj))

/-! ### Section 3: Classical Dual-Lattice Rounding Soundness -/

/-- **Noisy Dual-Lattice Inner-Product Error Bound**:
If a measured dual sample `w` approximates an exact dual vector `u` within `|w i - u i| ≤ ε`,
and a candidate integer relation `z` has `L¹` norm `∑ |z i| ≤ B` with `B * ε < 1/2`, then
`⟨w, z⟩` lies strictly within `1/2` of the exact integer `m = ⟨u, z⟩`. -/
theorem dual_lattice_inner_error_lt_half {d : ℕ} (w u : Fin d → ℝ) (z : Fin d → ℤ)
    (m : ℤ) (B ε : ℝ)
    (hε_nn : 0 ≤ ε)
    (hexact : ∑ i : Fin d, u i * (z i : ℝ) = (m : ℝ))
    (hnoise : ∀ i : Fin d, |w i - u i| ≤ ε)
    (hB : ∑ i : Fin d, |(z i : ℝ)| ≤ B)
    (hcond : B * ε < (1 : ℝ) / 2) :
    |(∑ i : Fin d, w i * (z i : ℝ)) - (m : ℝ)| < (1 : ℝ) / 2 := by
  have hdiff :
      (∑ i : Fin d, w i * (z i : ℝ)) - (m : ℝ) =
      ∑ i : Fin d, (w i - u i) * (z i : ℝ) := by
    rw [← hexact, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hdiff]
  calc |∑ i : Fin d, (w i - u i) * (z i : ℝ)|
      ≤ ∑ i : Fin d, |(w i - u i) * (z i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ε * |(z i : ℝ)| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hnoise i) (abs_nonneg _)
    _ = ε * ∑ i : Fin d, |(z i : ℝ)| := (Finset.mul_sum _ _ _).symm
    _ ≤ ε * B := mul_le_mul_of_nonneg_left hB hε_nn
    _ = B * ε := mul_comm _ _
    _ < (1 : ℝ) / 2 := hcond

/-- **Uniqueness of Nearest-Integer Rounding**:
Any two integers within `< 1/2` of the same real number `x` must be equal, so
`dual_lattice_inner_error_lt_half` uniquely recovers `m = ⟨u, z⟩`. -/
theorem unique_int_of_abs_sub_lt_half {x : ℝ} {m₁ m₂ : ℤ}
    (h₁ : |x - (m₁ : ℝ)| < (1 : ℝ) / 2)
    (h₂ : |x - (m₂ : ℝ)| < (1 : ℝ) / 2) :
    m₁ = m₂ := by
  have hdist : |(m₁ : ℝ) - (m₂ : ℝ)| < 1 := by
    have htri : |(m₁ : ℝ) - (m₂ : ℝ)| ≤ |(m₁ : ℝ) - x| + |x - (m₂ : ℝ)| := by
      have : (m₁ : ℝ) - (m₂ : ℝ) = ((m₁ : ℝ) - x) + (x - (m₂ : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    have hsym : |(m₁ : ℝ) - x| = |x - (m₁ : ℝ)| := abs_sub_comm _ _
    linarith
  have hcast : ((m₁ - m₂ : ℤ) : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by push_cast; ring
  rw [← hcast] at hdist
  have hlt1 : |m₁ - m₂| < (1 : ℤ) := by exact_mod_cast hdist
  have hbounds := abs_lt.mp hlt1
  omega

end QuantumLattice
end ClassGroupRegev
