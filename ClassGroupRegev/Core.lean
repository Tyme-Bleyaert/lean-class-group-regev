/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Class-Group Regev (`CG-Regev`) Quantum-Lattice Factoring Foundations

This module formalizes the algebraic, group-theoretic, Fourier-analytic, and
complexity-scaling foundations of **Class-Group Regev (`CG-Regev`)**, a synthesis
of Regev's (2023) multi-dimensional quantum lattice factoring with the imaginary
quadratic class group `Cl(-4N)` and Gauss's ambiguous-form splitting theory.

## Main Results

1. **Half-Width Reduced Form Bounds (`reduced_a_sq_le_neg_disc`,
   `reduced_half_width_bound`, `reduced_b_sq_le_half_width`):**
   Every reduced positive-definite binary quadratic form `(a, b, c)` of
   discriminant `Δ = b² - 4ac = -4N` satisfies `3 a² ≤ 4N` and `3 b² ≤ 4N`,
   bounding all stored form coordinates to `n/2 + 1` bits.
2. **Complete Gauss Ambiguous-Form Splitting (`ambiguous_case_b_zero`,
   `ambiguous_case_b_eq_a`, `ambiguous_case_a_eq_c`, `gauss_ambiguous_splitting`):**
   Every reduced ambiguous form `(a, b, c)` (`b = 0 ∨ |b| = a ∨ a = c`) of
   discriminant `-4N` yields an explicit integer factorization `u · v = N`.
3. **Multi-Dimensional Relation Lattice & 2-Torsion Half-Product Theorem
   (`cgEval_add`, `cgEval_sq_eq`, `cgRelationKernel`, `cgSquaredKernel`,
   `cgRelationKernel_le_cgSquaredKernel`, `cg_regev_half_product_order_two`):**
   For any finite abelian group `G` (modeling `Cl(-4N)`) and generators
   `g : Fin d → G`, every short vector `z` in the squared-generator relation
   lattice `L₂ = {z : ∏ (gᵢ²) ^ zᵢ = 1}` produces a 2-torsion element
   `a = ∏ gᵢ ^ zᵢ` with `a² = 1`, which is non-trivial iff `z ∉ L₀`.
4. **Quantum Fourier Dual-Lattice Orthogonality (`qft_geometric_orthogonality_div`,
   `qft_geometric_orthogonality_ndiv`):**
   Exact constructive (`= M`) and destructive (`= 0`) interference of the discrete
   Fourier sum `∑_{j=0}^{M-1} exp(2πi k j / M)`.
5. **Square-Root Determinant & Optimal-Dimension Advantage
   (`cg_regev_minkowski_sqrt_advantage`, `cg_regev_optimal_dim_scaling`):**
   Because `|Cl(-4N)| = Θ(N^(1/2))` versus `|(ℤ/Nℤ)*| = Θ(N)`, the Minkowski
   shortest-relation bound drops by a square root (`N^(1/(2d)) = √(N^(1/d))`),
   halving required exponent bits per coordinate at fixed `d` and halving
   `runs × squarings` at the balanced dimension `d_CG = √(n/2)`.
-/

namespace ClassGroupRegev

/-- A binary quadratic form `a x² + b x y + c y²` over `ℤ`. -/
structure BQF where
  a : ℤ
  b : ℤ
  c : ℤ

/-- The discriminant `Δ = b² - 4 a c` of a binary quadratic form. -/
def BQF.disc (f : BQF) : ℤ :=
  f.b ^ 2 - 4 * f.a * f.c

/-- Gauss reduction condition for a positive-definite binary quadratic form:
`0 < a`, `|b| ≤ a`, and `a ≤ c`. -/
def BQF.isReduced (f : BQF) : Prop :=
  0 < f.a ∧ |f.b| ≤ f.a ∧ f.a ≤ f.c

/-- A reduced form is ambiguous (order dividing 2 in `Cl(Δ)`) iff `b = 0`, `|b| = a`, or `a = c`. -/
def BQF.isAmbiguous (f : BQF) : Prop :=
  f.b = 0 ∨ |f.b| = f.a ∨ f.a = f.c

section BinaryQuadraticForms

/-- **Gauss Reduction Bound**: any reduced positive-definite form satisfies `3 a² ≤ -Δ`. -/
theorem reduced_a_sq_le_neg_disc (f : BQF) (hred : f.isReduced) :
    3 * f.a ^ 2 ≤ -f.disc := by
  rcases hred with ⟨ha, hb, hac⟩
  simp only [BQF.disc]
  have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by
    rw [← sq_abs f.b]
    exact pow_le_pow_left₀ (abs_nonneg f.b) hb 2
  nlinarith

/-- **Half-Width Operand Bound (`a`)**: any reduced form of discriminant `-4N` satisfies
`3 a² ≤ 4N`, keeping `a` within `n/2 + 1` bits. -/
theorem reduced_half_width_bound (f : BQF) (N : ℤ) (hred : f.isReduced)
    (hdisc : f.disc = -4 * N) :
    3 * f.a ^ 2 ≤ 4 * N := by
  have h := reduced_a_sq_le_neg_disc f hred
  linarith

/-- **Half-Width Operand Bound (`b`)**: any reduced form of discriminant `-4N` satisfies
`3 b² ≤ 4N`. -/
theorem reduced_b_sq_le_half_width (f : BQF) (N : ℤ) (hred : f.isReduced)
    (hdisc : f.disc = -4 * N) :
    3 * f.b ^ 2 ≤ 4 * N := by
  have ha := reduced_half_width_bound f N hred hdisc
  have hb2 : f.b ^ 2 ≤ f.a ^ 2 := by
    rw [← sq_abs f.b]
    exact pow_le_pow_left₀ (abs_nonneg f.b) hred.2.1 2
  linarith

/-- **Gauss Ambiguous Splitting — Case 1 (`b = 0`)**: `a · c = N`. -/
theorem ambiguous_case_b_zero (f : BQF) (N : ℤ)
    (hdisc : f.disc = -4 * N) (hb : f.b = 0) :
    f.a * f.c = N := by
  simp only [BQF.disc, hb] at hdisc
  linarith

/-- **Gauss Ambiguous Splitting — Case 2 (`|b| = a`)**: `2 ∣ a` and `(a / 2) · (2c - a / 2) = N`. -/
theorem ambiguous_case_b_eq_a (f : BQF) (N : ℤ)
    (hdisc : f.disc = -4 * N) (hba : |f.b| = f.a) :
    2 ∣ f.a ∧ (f.a / 2) * (2 * f.c - f.a / 2) = N := by
  have hsq : f.b ^ 2 = f.a ^ 2 := by
    rw [← sq_abs f.b, hba]
  have heq : f.a ^ 2 = 4 * (f.a * f.c - N) := by
    simp only [BQF.disc] at hdisc
    linarith
  have hdvd : (2 : ℤ) ∣ f.a := by
    have h2sq : (2 : ℤ) ∣ f.a * f.a := ⟨2 * (f.a * f.c - N), by linarith⟩
    exact Int.prime_two.dvd_or_dvd h2sq |>.elim id id
  rcases hdvd with ⟨k, hk⟩
  refine ⟨⟨k, hk⟩, ?_⟩
  have hdiv : f.a / 2 = k := by omega
  rw [hdiv]
  rw [hk] at heq
  nlinarith [heq]

/-- **Gauss Ambiguous Splitting — Case 3 (`a = c`)**:
`2 ∣ b` and `(a - b / 2) · (a + b / 2) = N`. -/
theorem ambiguous_case_a_eq_c (f : BQF) (N : ℤ)
    (hdisc : f.disc = -4 * N) (hac : f.a = f.c) :
    2 ∣ f.b ∧ (f.a - f.b / 2) * (f.a + f.b / 2) = N := by
  have heq : f.b ^ 2 = 4 * (f.a ^ 2 - N) := by
    simp only [BQF.disc] at hdisc
    rw [← hac] at hdisc
    linarith
  have hdvd : (2 : ℤ) ∣ f.b := by
    have h2sq : (2 : ℤ) ∣ f.b * f.b := ⟨2 * (f.a ^ 2 - N), by linarith⟩
    exact Int.prime_two.dvd_or_dvd h2sq |>.elim id id
  rcases hdvd with ⟨k, hk⟩
  refine ⟨⟨k, hk⟩, ?_⟩
  have hdiv : f.b / 2 = k := by omega
  rw [hdiv]
  rw [hk] at heq
  nlinarith [heq]

/-- **Unified Gauss Ambiguous-Form Splitting Theorem**: every ambiguous form of
discriminant `-4N` produces an explicit integer factorization `u · v = N`. -/
theorem gauss_ambiguous_splitting (f : BQF) (N : ℤ)
    (hdisc : f.disc = -4 * N) (hamb : f.isAmbiguous) :
    ∃ u v : ℤ, u * v = N ∧
      ((f.b = 0 ∧ u = f.a ∧ v = f.c) ∨
       (|f.b| = f.a ∧ u = f.a / 2 ∧ v = 2 * f.c - f.a / 2) ∨
       (f.a = f.c ∧ u = f.a - f.b / 2 ∧ v = f.a + f.b / 2)) := by
  rcases hamb with hb | hba | hac
  · exact ⟨f.a, f.c, ambiguous_case_b_zero f N hdisc hb, Or.inl ⟨hb, rfl, rfl⟩⟩
  · exact ⟨f.a / 2, 2 * f.c - f.a / 2, (ambiguous_case_b_eq_a f N hdisc hba).2,
      Or.inr (Or.inl ⟨hba, rfl, rfl⟩)⟩
  · exact ⟨f.a - f.b / 2, f.a + f.b / 2, (ambiguous_case_a_eq_c f N hdisc hac).2,
      Or.inr (Or.inr ⟨hac, rfl, rfl⟩)⟩

/-- **Split Prime Ideal Construction**: if `b² ≡ -4N (mod 4p)` (`p ≠ 0`), then
`(p, b, (b² + 4N)/(4p))` has exact discriminant `-4N`. -/
theorem split_prime_ideal_disc (N p b : ℤ) (hp : p ≠ 0)
    (hcong : (4 * p) ∣ (b ^ 2 + 4 * N)) :
    (BQF.mk p b ((b ^ 2 + 4 * N) / (4 * p))).disc = -4 * N := by
  simp only [BQF.disc]
  have hmul : 4 * p * ((b ^ 2 + 4 * N) / (4 * p)) = b ^ 2 + 4 * N :=
    Int.mul_ediv_cancel' hcong
  have hp4 : 4 * p ≠ 0 := mul_ne_zero (by norm_num) hp
  linarith [hmul, hp4]

end BinaryQuadraticForms

section MultiDimClassGroupLattice

variable {G : Type*} [CommGroup G] {d : ℕ}

/-- Multi-dimensional generator evaluation `∏_{i : Fin d} g_i^{z_i}` in an abelian group `G`. -/
def cgEval (g : Fin d → G) (z : Fin d → ℤ) : G :=
  ∏ i : Fin d, g i ^ z i

/-- Homomorphism property: `cgEval g (z + w) = cgEval g z * cgEval g w`. -/
theorem cgEval_add (g : Fin d → G) (z w : Fin d → ℤ) :
    cgEval g (z + w) = cgEval g z * cgEval g w := by
  simp only [cgEval, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- Zero exponent evaluates to the identity `1 ∈ G`. -/
theorem cgEval_zero (g : Fin d → G) :
    cgEval g 0 = 1 := by
  simp [cgEval]

/-- Negation property: `cgEval g (-z) = (cgEval g z)⁻¹`. -/
theorem cgEval_neg (g : Fin d → G) (z : Fin d → ℤ) :
    cgEval g (-z) = (cgEval g z)⁻¹ := by
  simp only [cgEval, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

/-- Squaring every generator squares the multi-dimensional evaluation:
`∏ (gᵢ²)^{zᵢ} = (∏ gᵢ^{zᵢ})²`. -/
theorem cgEval_sq_eq (g : Fin d → G) (z : Fin d → ℤ) :
    cgEval (fun i => g i ^ (2 : ℕ)) z = (cgEval g z) ^ (2 : ℕ) := by
  simp only [cgEval, sq, mul_zpow, Finset.prod_mul_distrib]

/-- The exact relation lattice `L₀ = {z ∈ ℤᵈ : ∏ gᵢ^{zᵢ} = 1}`. -/
def cgRelationKernel (g : Fin d → G) : AddSubgroup (Fin d → ℤ) where
  carrier := {z | cgEval g z = 1}
  zero_mem' := cgEval_zero g
  add_mem' := fun ha hb => by
    change cgEval g _ = 1 at ha hb ⊢
    rw [cgEval_add, ha, hb, mul_one]
  neg_mem' := fun ha => by
    change cgEval g _ = 1 at ha ⊢
    rw [cgEval_neg, ha, inv_one]

/-- The CG-Regev principal-genus relation lattice `L₂ = {z ∈ ℤᵈ : ∏ (gᵢ²)^{zᵢ} = 1}`. -/
def cgSquaredKernel (g : Fin d → G) : AddSubgroup (Fin d → ℤ) :=
  cgRelationKernel (fun i => g i ^ (2 : ℕ))

/-- Every exact relation lies inside the squared-generator relation lattice: `L₀ ≤ L₂`. -/
theorem cgRelationKernel_le_cgSquaredKernel (g : Fin d → G) :
    cgRelationKernel g ≤ cgSquaredKernel g := by
  intro z hz
  change cgEval (fun i => g i ^ (2 : ℕ)) z = 1
  rw [cgEval_sq_eq]
  change cgEval g z = 1 at hz
  rw [hz, one_pow]

/-- **CG-Regev Half-Product 2-Torsion Theorem**: every vector `z ∈ L₂` yields a
half-product `a = ∏ gᵢ^{zᵢ}` satisfying `a² = 1` (an ambiguous form in `Cl(-4N)`),
and `a ≠ 1 ↔ z ∉ L₀`. -/
theorem cg_regev_half_product_order_two (g : Fin d → G) (z : Fin d → ℤ)
    (hz : z ∈ cgSquaredKernel g) :
    (cgEval g z) ^ (2 : ℕ) = 1 ∧ (cgEval g z ≠ 1 ↔ z ∉ cgRelationKernel g) := by
  have hsq : (cgEval g z) ^ (2 : ℕ) = 1 := by
    rw [← cgEval_sq_eq]
    exact hz
  exact ⟨hsq, Iff.rfl⟩

end MultiDimClassGroupLattice

section QuantumFourierAndScaling

/-- **QFT Constructive Interference on the Dual Lattice**: when `M ∣ k` (`M ≥ 1`),
`∑_{j=0}^{M-1} exp(2πi k j / M) = M`. -/
theorem qft_geometric_orthogonality_div (M : ℕ) (k : ℤ) (hM : 0 < M)
    (hdiv : (M : ℤ) ∣ k) :
    (∑ j ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ))) = (M : ℂ) := by
  rcases hdiv with ⟨q, rfl⟩
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hterm : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((M : ℂ) * (q : ℂ)) * (j : ℂ) / (M : ℂ)) = 1 := by
    intro j
    have heq : 2 * Real.pi * Complex.I * ((M : ℂ) * (q : ℂ)) * (j : ℂ) / (M : ℂ) =
        ((q * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hM0]
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I (q * (j : ℤ))
  simp [hterm]

/-- **QFT Destructive Interference off the Dual Lattice**: when `¬ (M ∣ k)` (`M ≥ 1`),
`∑_{j=0}^{M-1} exp(2πi k j / M) = 0`. -/
theorem qft_geometric_orthogonality_ndiv (M : ℕ) (k : ℤ) (hM : 0 < M)
    (hndiv : ¬ ((M : ℤ) ∣ k)) :
    (∑ j ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ))) = 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (M : ℂ)) = ω ^ j := by
    intro j
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  simp_rw [hpow]
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨q, hq⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hratio : (k : ℂ) / (M : ℂ) = (q : ℂ) := by
      have h' : ((k : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((k : ℂ) / (M : ℂ)) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
      exact mul_right_cancel₀ hpi h'
    have hkeq : (k : ℂ) = ((M : ℤ) * q : ℤ) := by
      push_cast
      exact (div_eq_iff hM0).mp hratio |>.trans (mul_comm _ _)
    have hkz : k = (M : ℤ) * q := Int.cast_injective hkeq
    exact hndiv ⟨q, hkz⟩
  have hωM : ω ^ M = 1 := by
    rw [← Complex.exp_natCast_mul]
    have heq : (M : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hM0]
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hgeom := geom_sum_mul ω M
  rw [hωM, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne_one)

/-- **Square-Root Minkowski Determinant Advantage**: if `0 ≤ det_CG ≤ √N` and `N ≤ det_Regev`
(`N > 0`, `d ≥ 1`), then the Minkowski shortest-relation scale satisfies
`det_CG^(1/d) ≤ √(det_Regev^(1/d))`, halving exponent bit-length per coordinate at fixed `d`. -/
theorem cg_regev_minkowski_sqrt_advantage (N det_CG det_Regev : ℝ) (d : ℕ)
    (hN : 0 < N) (hd : 0 < d) (hCG0 : 0 ≤ det_CG)
    (hCG : det_CG ≤ Real.sqrt N) (hReg : N ≤ det_Regev) :
    det_CG ^ (1 / (d : ℝ)) ≤ Real.sqrt (det_Regev ^ (1 / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hinv_pos : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have h1 : det_CG ^ (1 / (d : ℝ)) ≤ (Real.sqrt N) ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow hCG0 hCG hinv_pos
  have h2 : (Real.sqrt N) ^ (1 / (d : ℝ)) = Real.sqrt (N ^ (1 / (d : ℝ))) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hN),
      ← Real.rpow_mul (le_of_lt hN), mul_comm]
  have h3 : Real.sqrt (N ^ (1 / (d : ℝ))) ≤ Real.sqrt (det_Regev ^ (1 / (d : ℝ))) :=
    Real.sqrt_le_sqrt (Real.rpow_le_rpow (le_of_lt hN) hReg hinv_pos)
  linarith

/-- **Balanced Dimension & Squaring Halving**: at the optimal balanced dimensions
`d_CG = √(n / 2)` vs `d_Regev = √n` (`n > 0`), both the lattice dimension and the
squarings-per-run drop by `√2`, giving an exact `2×` reduction in `runs × squarings`. -/
theorem cg_regev_optimal_dim_scaling (n : ℝ) (hn : 0 < n) :
    let d_CG := Real.sqrt (n / 2)
    let d_Regev := Real.sqrt n
    d_CG * ((n / 2) / d_CG) = (1 / 2) * (d_Regev * (n / d_Regev)) := by
  intro d_CG d_Regev
  have hCG_ne : d_CG ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hReg_ne : d_Regev ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn)
  rw [mul_div_cancel₀ _ hCG_ne, mul_div_cancel₀ _ hReg_ne]
  ring

end QuantumFourierAndScaling

end ClassGroupRegev
