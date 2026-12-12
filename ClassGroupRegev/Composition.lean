/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import ClassGroupRegev.Core
import Mathlib.RingTheory.Coprime.Basic

/-!
# Concrete `BQF` Reduction, Dirichlet Composition (`NUDUPL`), and Genus Splitting

This module bridges the concrete binary quadratic form (`BQF`) representation in
`ClassGroupRegev.Core` with the class-group arithmetic executed inside a `CG-Regev`
quantum circuit:

1. **Unimodular Equivalence & Gauss Reduction Steps** (`bqfTransform`, `bqfTransform_disc`,
   `bqfNormalize`, `bqfNormalize_disc`, `bqfNormalize_exists_abs_le`, `bqfSwap`,
   `bqfSwap_disc`, `bqfSwap_strict_decrease`): Proves `SL₂(ℤ)` discriminant invariance,
   existence of the normalizing shear `|b'| ≤ a`, and strict descent of `a` under inversion.
2. **Concrete Dirichlet Squaring (`NUDUPL`)** (`bqfSquare`, `bqfSquare_disc`,
   `bqfSquare_b_modEq`): Gives the explicit division-free formula for squaring a form
   `(a, b, c)` with `u · b + v · a = 1`, proving exact discriminant preservation.
3. **Concrete Dirichlet Composition** (`bqfCompose_dvd`, `bqfCompose`, `bqfCompose_disc`):
   Proves exact divisibility and discriminant preservation for composing two forms of equal
   discriminant with coprime leading coefficients `u · a₁ + v · a₂ = 1`.
4. **Semiprime Non-Trivial 2-Torsion & Splitting Probability**
   (`semiprime_nontrivial_ambiguous_form`, `splitting_prob_ge_half`,
   `k_runs_failure_prob_le`): Proves every odd semiprime `N = p · q` (`1 < p < q`) admits a
   non-trivial reduced ambiguous form `(p, 0, q)` in `Cl(-4N)`, and bounds the non-trivial
   splitting probability by `≥ 1/2` per run (`≤ (1/2)^k` failure over `k` runs).
-/

namespace ClassGroupRegev
namespace Composition

/-! ### Section 1: `SL₂(ℤ)` Equivalence and Gauss Reduction Steps -/

/-- General integer linear substitution `(x, y) ↦ (α x + β y, γ x + δ y)` on `BQF`. -/
def bqfTransform (f : BQF) (α β γ δ : ℤ) : BQF where
  a := f.a * α ^ 2 + f.b * α * γ + f.c * γ ^ 2
  b := 2 * f.a * α * β + f.b * (α * δ + β * γ) + 2 * f.c * γ * δ
  c := f.a * β ^ 2 + f.b * β * δ + f.c * δ ^ 2

/-- **`SL₂(ℤ)` Discriminant Invariance**: any unimodular change of variables
(`α δ - β γ = 1`) preserves `f.disc`. -/
theorem bqfTransform_disc (f : BQF) (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1) :
    (bqfTransform f α β γ δ).disc = f.disc := by
  simp only [bqfTransform, BQF.disc]
  have hid :
      (2 * f.a * α * β + f.b * (α * δ + β * γ) + 2 * f.c * γ * δ) ^ 2 -
        4 * (f.a * α ^ 2 + f.b * α * γ + f.c * γ ^ 2) *
            (f.a * β ^ 2 + f.b * β * δ + f.c * δ ^ 2) =
      (α * δ - β * γ) ^ 2 * (f.b ^ 2 - 4 * f.a * f.c) := by ring
  rw [hid, hdet, one_pow, one_mul]

/-- Gauss shear normalization step `(x, y) ↦ (x + q y, y)`. -/
def bqfNormalize (f : BQF) (q : ℤ) : BQF where
  a := f.a
  b := f.b + 2 * q * f.a
  c := f.c + q * f.b + q ^ 2 * f.a

/-- Shear normalization preserves the discriminant identically. -/
theorem bqfNormalize_disc (f : BQF) (q : ℤ) :
    (bqfNormalize f q).disc = f.disc := by
  simp only [bqfNormalize, BQF.disc]
  ring

/-- **Existence of Centered Shear**: for any form with `0 < f.a`, there exists `q : ℤ`
such that `|(bqfNormalize f q).b| ≤ f.a`. -/
theorem bqfNormalize_exists_abs_le (f : BQF) (ha : 0 < f.a) :
    ∃ q : ℤ, |(bqfNormalize f q).b| ≤ f.a := by
  have h2a : 0 < 2 * f.a := by omega
  set r : ℤ := (f.b + f.a) % (2 * f.a)
  set k : ℤ := (f.b + f.a) / (2 * f.a)
  have hdiv : 2 * f.a * k + r = f.b + f.a := Int.mul_ediv_add_emod (f.b + f.a) (2 * f.a)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt h2a)
  have hr_lt : r < 2 * f.a := Int.emod_lt_of_pos _ h2a
  refine ⟨-k, ?_⟩
  simp only [bqfNormalize]
  have hb' : f.b + 2 * (-k) * f.a = r - f.a := by linarith
  rw [hb', abs_le]
  omega

/-- Gauss inversion step `(x, y) ↦ (y, -x)` swapping `a` and `c` and negating `b`. -/
def bqfSwap (f : BQF) : BQF where
  a := f.c
  b := -f.b
  c := f.a

/-- Inversion preserves the discriminant identically. -/
theorem bqfSwap_disc (f : BQF) : (bqfSwap f).disc = f.disc := by
  simp only [bqfSwap, BQF.disc]
  ring

/-- **Gauss Reduction Termination Measure**: whenever a form is not yet reduced because
`0 < f.c < f.a`, `bqfSwap` strictly decreases the positive leading coefficient `a`. -/
theorem bqfSwap_strict_decrease (f : BQF) (hc : 0 < f.c) (hlt : f.c < f.a) :
    0 < (bqfSwap f).a ∧ (bqfSwap f).a < f.a :=
  ⟨hc, hlt⟩

/-! ### Section 2: Concrete Dirichlet Squaring (`NUDUPL`) and Composition -/

/-- Explicit division-free **Dirichlet Squaring** of `f = (a, b, c)` given Bézout
coefficients `u · b + v · a = 1` (`gcd(a, b) = 1`):
`(a², b - 2 a c u, c v + (c u)²)`. -/
def bqfSquare (f : BQF) (u v : ℤ) : BQF where
  a := f.a ^ 2
  b := f.b - 2 * f.a * f.c * u
  c := f.c * v + (f.c * u) ^ 2

/-- **`NUDUPL` Squaring Discriminant Invariance**: whenever `u · b + v · a = 1`,
`bqfSquare f u v` has the exact same discriminant as `f`. -/
theorem bqfSquare_disc (f : BQF) (u v : ℤ) (hbez : u * f.b + v * f.a = 1) :
    (bqfSquare f u v).disc = f.disc := by
  simp only [bqfSquare, BQF.disc]
  have hid :
      (f.b - 2 * f.a * f.c * u) ^ 2 - 4 * f.a ^ 2 * (f.c * v + (f.c * u) ^ 2) =
      f.b ^ 2 - 4 * f.a * f.c * (u * f.b + v * f.a) := by ring
  rw [hid, hbez, mul_one]

/-- The middle coefficient of `bqfSquare f u v` satisfies `B ≡ f.b [ZMOD 2 * f.a]`. -/
theorem bqfSquare_b_modEq (f : BQF) (u v : ℤ) :
    (bqfSquare f u v).b ≡ f.b [ZMOD 2 * f.a] := by
  simp only [bqfSquare]
  rw [Int.modEq_iff_dvd]
  refine ⟨f.c * u, ?_⟩
  ring

/-- **Dirichlet Composition Exact Divisibility**: for two forms `f₁, f₂` of equal
discriminant with coprime leading coefficients `u · a₁ + v · a₂ = 1`, the composed middle
coefficient `B = u · a₁ · b₂ + v · a₂ · b₁` satisfies `4 a₁ a₂ ∣ B² - f₁.disc`. -/
theorem bqfCompose_dvd (f₁ f₂ : BQF) (u v : ℤ)
    (hdisc : f₁.disc = f₂.disc) (hbez : u * f₁.a + v * f₂.a = 1) :
    4 * (f₁.a * f₂.a) ∣ (u * f₁.a * f₂.b + v * f₂.a * f₁.b) ^ 2 - f₁.disc := by
  set B : ℤ := u * f₁.a * f₂.b + v * f₂.a * f₁.b
  have hparity : (2 : ℤ) ∣ f₂.b - f₁.b := by
    have hsq : (2 : ℤ) ∣ (f₂.b - f₁.b) * (f₂.b + f₁.b) := by
      have hdiff : f₂.b ^ 2 - f₁.b ^ 2 = 4 * (f₂.a * f₂.c - f₁.a * f₁.c) := by
        simp only [BQF.disc] at hdisc
        linarith
      refine ⟨2 * (f₂.a * f₂.c - f₁.a * f₁.c), ?_⟩
      linarith
    have hcases := Int.prime_two.dvd_or_dvd hsq
    rcases hcases with h1 | h2
    · exact h1
    · rcases h2 with ⟨t, ht⟩
      exact ⟨t - f₁.b, by linarith⟩
  rcases hparity with ⟨s, hs⟩
  have hB1 : B - f₁.b = 2 * u * f₁.a * s := by
    dsimp only [B]
    have h1 : B - f₁.b = u * f₁.a * (f₂.b - f₁.b) - (1 - (u * f₁.a + v * f₂.a)) * f₁.b := by
      dsimp only [B]; ring
    rw [h1, hbez, hs]; ring
  have hB2 : B - f₂.b = -2 * v * f₂.a * s := by
    have h2 : B - f₂.b = v * f₂.a * (f₁.b - f₂.b) - (1 - (u * f₁.a + v * f₂.a)) * f₂.b := by
      dsimp only [B]; ring
    have hs' : f₁.b - f₂.b = -(2 * s) := by linarith
    rw [h2, hbez, hs']; ring
  have hdvd1 : 4 * f₁.a ∣ B ^ 2 - f₁.disc := by
    have heq : B ^ 2 - f₁.disc = (B - f₁.b) * (B + f₁.b) + 4 * f₁.a * f₁.c := by
      simp only [BQF.disc]; ring
    have hBplus : B + f₁.b = 2 * (f₁.b + u * f₁.a * s) := by linarith
    rw [heq, hB1, hBplus]
    refine ⟨u * s * (f₁.b + u * f₁.a * s) + f₁.c, ?_⟩
    ring
  have hdvd2 : 4 * f₂.a ∣ B ^ 2 - f₁.disc := by
    rw [hdisc]
    have heq : B ^ 2 - f₂.disc = (B - f₂.b) * (B + f₂.b) + 4 * f₂.a * f₂.c := by
      simp only [BQF.disc]; ring
    have hBplus : B + f₂.b = 2 * (f₂.b - v * f₂.a * s) := by linarith
    rw [heq, hB2, hBplus]
    refine ⟨-(v * s * (f₂.b - v * f₂.a * s)) + f₂.c, ?_⟩
    ring
  rcases hdvd1 with ⟨q₁, hq₁⟩
  rcases hdvd2 with ⟨q₂, hq₂⟩
  have h4q : f₁.a * q₁ = f₂.a * q₂ := by linarith
  have hcop : IsCoprime f₁.a f₂.a := ⟨u, v, hbez⟩
  have ha2_dvd_q1 : f₂.a ∣ q₁ := hcop.symm.dvd_of_dvd_mul_left ⟨q₂, h4q⟩
  rcases ha2_dvd_q1 with ⟨q, rfl⟩
  exact ⟨q, by linarith⟩

/-- Explicit **Dirichlet Composition** of two forms with coprime `a₁, a₂`
(`u · a₁ + v · a₂ = 1`). -/
def bqfCompose (f₁ f₂ : BQF) (u v : ℤ) : BQF :=
  let B := u * f₁.a * f₂.b + v * f₂.a * f₁.b
  ⟨f₁.a * f₂.a, B, (B ^ 2 - f₁.disc) / (4 * (f₁.a * f₂.a))⟩

/-- **Dirichlet Composition Discriminant Invariance**: `bqfCompose f₁ f₂ u v` preserves
the common discriminant `Δ` whenever `u · a₁ + v · a₂ = 1` and `f₁.disc = f₂.disc`. -/
theorem bqfCompose_disc (f₁ f₂ : BQF) (u v : ℤ)
    (hdisc : f₁.disc = f₂.disc) (hbez : u * f₁.a + v * f₂.a = 1) :
    (bqfCompose f₁ f₂ u v).disc = f₁.disc := by
  have hdvd := bqfCompose_dvd f₁ f₂ u v hdisc hbez
  have hmul : 4 * (f₁.a * f₂.a) *
      (((u * f₁.a * f₂.b + v * f₂.a * f₁.b) ^ 2 - f₁.disc) / (4 * (f₁.a * f₂.a))) =
      (u * f₁.a * f₂.b + v * f₂.a * f₁.b) ^ 2 - f₁.disc :=
    Int.mul_ediv_cancel' hdvd
  dsimp only [bqfCompose, BQF.disc]
  have h4 : 4 * (f₁.a * f₂.a) *
      (((u * f₁.a * f₂.b + v * f₂.a * f₁.b) ^ 2 - (f₁.b ^ 2 - 4 * f₁.a * f₁.c)) /
        (4 * (f₁.a * f₂.a))) =
      (u * f₁.a * f₂.b + v * f₂.a * f₁.b) ^ 2 - (f₁.b ^ 2 - 4 * f₁.a * f₁.c) := by
    simpa only [BQF.disc] using hmul
  linarith

/-! ### Section 3: Semiprime Genus Theory & Splitting Probability -/

/-- **Existence of a Non-Trivial Reduced Ambiguous Form for Semiprimes**:
Every composite `N = p · q` with `1 < p < q` admits a reduced ambiguous form
`f = (p, 0, q)` of discriminant `-4N` distinct from the principal form `(1, 0, N)`,
yielding the exact non-trivial factorization `p · q = N`. -/
theorem semiprime_nontrivial_ambiguous_form {N p q : ℤ}
    (hp : 1 < p) (hpq : p < q) (hN : p * q = N) :
    let f : BQF := ⟨p, 0, q⟩
    f.disc = -4 * N ∧ f.isReduced ∧ f.isAmbiguous ∧
      f ≠ ⟨1, 0, N⟩ ∧ (1 < f.a ∧ f.a < N ∧ f.a * f.c = N) := by
  intro f
  have hdisc : f.disc = -4 * N := by
    simp only [f, BQF.disc]; linarith
  have hred : f.isReduced := by
    simp only [f, BQF.isReduced, abs_zero]
    omega
  have hamb : f.isAmbiguous := Or.inl rfl
  have hne : f ≠ ⟨1, 0, N⟩ := by
    intro heq
    have ha : p = 1 := congrArg BQF.a heq
    omega
  have hp_lt_N : p < N := by nlinarith
  exact ⟨hdisc, hred, hamb, hne, hp, hp_lt_N, hN⟩

/-- **Single-Run 2-Torsion Splitting Probability (`≥ 1/2`)**:
Whenever the 2-torsion quotient `[L₂ : L₀] = m ≥ 2`, the fraction of non-trivial
relations `(m - 1) / m` is at least `1 / 2`. -/
theorem splitting_prob_ge_half (m : ℝ) (hm : 2 ≤ m) :
    (1 : ℝ) / 2 ≤ (m - 1) / m := by
  have hm_pos : 0 < m := by linarith
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hm_pos]
  linarith

/-- **Multi-Run Exponential Failure Decay**:
Across `k` independent runs each missing a non-trivial 2-torsion element with probability
`1 / m` (`m ≥ 2`), the cumulative failure probability `(1 / m)^k` is at most `(1 / 2)^k`. -/
theorem k_runs_failure_prob_le (m : ℝ) (hm : 2 ≤ m) (k : ℕ) :
    (1 / m) ^ k ≤ (1 / 2 : ℝ) ^ k := by
  have hm_pos : 0 < m := by linarith
  have h1 : 1 / m ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact pow_le_pow_left₀ (by positivity) h1 k

end Composition
end ClassGroupRegev
