/-
Copyright (c) 2026 Tyme Bleyaert. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyme Bleyaert
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant-Time Bernstein–Yang `divstep` Invariants for Quantum `NUDUPL`

Quantum implementations of `CG-Regev` squaring (`NUDUPL`) face a circuit-depth bottleneck
when computing `gcd(a, b)` via variable-iteration Euclidean division, because quantum
circuits must pad and uncompute data-dependent `while` loops to worst-case depth.

This module formalizes the exact algebraic invariants of **Bernstein–Yang (2019)
constant-time `divsteps`** as a fixed-iteration, branch-regular replacement inside
half-width quantum `NUDUPL`:

1. **Exact State Transition (`DivstepState`, `divstepInit`, `divstep`, `divstepRun`)**:
   Tracks `(δ, f, g)` together with the `2 × 2` Bézout transition matrix `(u, v; q, r)`.
2. **Parity, Divisibility & `2^k`-Bézout Invariants** (`divstep_preserves_f_odd`,
   `divstep_step_bezout`, `divstep_step_det`, `divstepRun_invariants`):
   Proves by induction that for every `k : ℕ` (with `f₀` odd), `f_k` remains odd,
   `u_k f₀ + v_k g₀ = 2^k f_k`, `q_k f₀ + r_k g₀ = 2^k g_k`, and `u_k r_k - v_k q_k = 2^k`.
3. **Odd-GCD Preservation & Modular-Inverse Extraction** (`divstep_preserves_odd_dvd`,
   `divstepRun_preserves_odd_dvd`, `divstep_extract_mod_inv`):
   Proves that every odd common divisor of `(f₀, g₀)` is preserved identically across all
   `k` steps, and when `f_k = 1`, multiplying `v_k` by the fixed precomputed constant
   `inv2k ≡ 2^(-k) [ZMOD f₀]` yields the exact Bézout inverse `b⁻¹ mod a` needed by
   `Composition.bqfSquare`.
4. **Recursive `jumpdivsteps` Block Composition & `2^j`-Locality** (`divstepRunFrom`,
   `divstepRunFrom_invariants`, `jumpdivsteps_matrix_compose`,
   `divstep_step_mod_pow_two_locality`, `divstepRunFrom_mod_pow_two_locality`,
   `jumpdivsteps_truncation_sound`):
   Proves that composing two consecutive `divstep` transition matrices multiplies the
   `2^j`-scaled Bézout invariants cleanly, and that the transition matrix and final `δ`
   of `j` steps depend only on `(δ, f₀ mod 2^j, g₀ mod 2^j)`, justifying `jumpdivsteps`'
   `j`-bit truncation.
5. **Reversible Toffoli Cost Crossover** (`cg_regev_gate_advantage_iff`):
   Gives the exact algebraic crossover condition under which `CG-Regev`'s `2×` reduction
   in total squarings outweighs per-step `NUDUPL` gate overhead relative to mod-`N` Regev.
-/

namespace ClassGroupRegev
namespace DivstepCircuit

/-- Complete state of a Bernstein–Yang `divstep` transition tracking `(δ, f, g)` and
the `2 × 2` scaled Bézout matrix `[[u, v], [q, r]]`. -/
@[ext]
structure DivstepState where
  delta : ℤ
  f : ℤ
  g : ℤ
  u : ℤ
  v : ℤ
  q : ℤ
  r : ℤ
  deriving DecidableEq, Repr

/-- Initial `divstep` state for inputs `(f₀, g₀)` with `δ₀ = 1` and identity matrix. -/
def divstepInit (f₀ g₀ : ℤ) : DivstepState :=
  ⟨1, f₀, g₀, 1, 0, 0, 1⟩

/-- Single constant-time Bernstein–Yang `divstep` transition.
- When `0 < δ` and `g` is odd: swap/subtract `(1 - δ, g, (g - f) / 2)`.
- When `g` is odd and `δ ≤ 0`: add `(1 + δ, f, (g + f) / 2)`.
- When `g` is even: halve `(1 + δ, f, g / 2)`. -/
def divstep (st : DivstepState) : DivstepState :=
  if 0 < st.delta ∧ st.g % 2 ≠ 0 then
    ⟨1 - st.delta, st.g, (st.g - st.f) / 2,
      2 * st.q, 2 * st.r, st.q - st.u, st.r - st.v⟩
  else if st.g % 2 ≠ 0 then
    ⟨1 + st.delta, st.f, (st.g + st.f) / 2,
      2 * st.u, 2 * st.v, st.q + st.u, st.r + st.v⟩
  else
    ⟨1 + st.delta, st.f, st.g / 2,
      2 * st.u, 2 * st.v, st.q, st.r⟩

/-- Iterate `divstep` for a fixed, data-independent number `k` of iterations. -/
def divstepRun (f₀ g₀ : ℤ) : ℕ → DivstepState
  | 0 => divstepInit f₀ g₀
  | k + 1 => divstep (divstepRun f₀ g₀ k)

/-- Every `divstep` preserves oddness of `f` (`f % 2 ≠ 0`). -/
theorem divstep_preserves_f_odd (st : DivstepState) (hf : st.f % 2 ≠ 0) :
    (divstep st).f % 2 ≠ 0 := by
  unfold divstep
  split_ifs with h1 h2
  · exact h1.2
  · exact hf
  · exact hf

/-- Exact `2`-scaled single-step update of `(f, g)`:
`2 * st'.f` and `2 * st'.g` are exact integer linear combinations of `st.f` and `st.g`,
preserving the `2^k`-scaled Bézout relations with zero remainder. -/
theorem divstep_step_bezout (st : DivstepState) (f₀ g₀ : ℤ) (k : ℕ)
    (hf : st.f % 2 ≠ 0)
    (h1 : st.u * f₀ + st.v * g₀ = 2 ^ k * st.f)
    (h2 : st.q * f₀ + st.r * g₀ = 2 ^ k * st.g) :
    (divstep st).u * f₀ + (divstep st).v * g₀ = 2 ^ (k + 1) * (divstep st).f ∧
    (divstep st).q * f₀ + (divstep st).r * g₀ = 2 ^ (k + 1) * (divstep st).g := by
  unfold divstep
  split_ifs with ha hb
  · have hfg : 2 * ((st.g - st.f) / 2) = st.g - st.f := by omega
    constructor
    · calc (2 * st.q) * f₀ + (2 * st.r) * g₀
          = 2 * (st.q * f₀ + st.r * g₀) := by ring
        _ = 2 * (2 ^ k * st.g) := by rw [h2]
        _ = 2 ^ (k + 1) * st.g := by rw [pow_succ]; ring
    · calc (st.q - st.u) * f₀ + (st.r - st.v) * g₀
          = (st.q * f₀ + st.r * g₀) - (st.u * f₀ + st.v * g₀) := by ring
        _ = 2 ^ k * (st.g - st.f) := by rw [h1, h2]; ring
        _ = 2 ^ k * (2 * ((st.g - st.f) / 2)) := by rw [hfg]
        _ = 2 ^ (k + 1) * ((st.g - st.f) / 2) := by rw [pow_succ]; ring
  · have hfg : 2 * ((st.g + st.f) / 2) = st.g + st.f := by omega
    constructor
    · calc (2 * st.u) * f₀ + (2 * st.v) * g₀
          = 2 * (st.u * f₀ + st.v * g₀) := by ring
        _ = 2 * (2 ^ k * st.f) := by rw [h1]
        _ = 2 ^ (k + 1) * st.f := by rw [pow_succ]; ring
    · calc (st.q + st.u) * f₀ + (st.r + st.v) * g₀
          = (st.q * f₀ + st.r * g₀) + (st.u * f₀ + st.v * g₀) := by ring
        _ = 2 ^ k * (st.g + st.f) := by rw [h1, h2]; ring
        _ = 2 ^ k * (2 * ((st.g + st.f) / 2)) := by rw [hfg]
        _ = 2 ^ (k + 1) * ((st.g + st.f) / 2) := by rw [pow_succ]; ring
  · have hg : 2 * (st.g / 2) = st.g := by omega
    constructor
    · calc (2 * st.u) * f₀ + (2 * st.v) * g₀
          = 2 * (st.u * f₀ + st.v * g₀) := by ring
        _ = 2 * (2 ^ k * st.f) := by rw [h1]
        _ = 2 ^ (k + 1) * st.f := by rw [pow_succ]; ring
    · calc st.q * f₀ + st.r * g₀
          = 2 ^ k * st.g := h2
        _ = 2 ^ k * (2 * (st.g / 2)) := congrArg (2 ^ k * ·) hg.symm
        _ = 2 ^ (k + 1) * (st.g / 2) := by rw [pow_succ]; ring

/-- **Determinant Doubling Invariant**: every `divstep` doubles the determinant
`u · r - v · q` of the transition matrix. -/
theorem divstep_step_det (st : DivstepState) :
    (divstep st).u * (divstep st).r - (divstep st).v * (divstep st).q =
      2 * (st.u * st.r - st.v * st.q) := by
  unfold divstep
  split_ifs <;> ring

/-- **Full Induction Invariant of `divstepRun`**:
For any odd `f₀` and any fixed step count `k`, `st = divstepRun f₀ g₀ k` satisfies:
1. `st.f` is odd,
2. `st.u * f₀ + st.v * g₀ = 2^k * st.f`,
3. `st.q * f₀ + st.r * g₀ = 2^k * st.g`,
4. `st.u * st.r - st.v * st.q = 2^k`. -/
theorem divstepRun_invariants (f₀ g₀ : ℤ) (hf₀ : f₀ % 2 ≠ 0) (k : ℕ) :
    let st := divstepRun f₀ g₀ k
    st.f % 2 ≠ 0 ∧
    st.u * f₀ + st.v * g₀ = 2 ^ k * st.f ∧
    st.q * f₀ + st.r * g₀ = 2 ^ k * st.g ∧
    st.u * st.r - st.v * st.q = 2 ^ k := by
  induction k with
  | zero =>
    simp [divstepRun, divstepInit, hf₀]
  | succ m ih =>
    rcases ih with ⟨hf, h1, h2, hdet⟩
    have hbez := divstep_step_bezout (divstepRun f₀ g₀ m) f₀ g₀ m hf h1 h2
    refine ⟨divstep_preserves_f_odd _ hf, hbez.1, hbez.2, ?_⟩
    change (divstep (divstepRun f₀ g₀ m)).u * (divstep (divstepRun f₀ g₀ m)).r -
      (divstep (divstepRun f₀ g₀ m)).v * (divstep (divstepRun f₀ g₀ m)).q = 2 ^ (m + 1)
    rw [divstep_step_det, hdet, pow_succ]
    ring

/-- **Odd-Divisor Preservation (Single Step)**:
For any odd integer `d` (`IsCoprime d 2`), `d` divides both `st'.f` and `st'.g` if and
only if `d` divides both `st.f` and `st.g`. -/
theorem divstep_preserves_odd_dvd (st : DivstepState) (d : ℤ)
    (hf : st.f % 2 ≠ 0) (hd : IsCoprime d 2) :
    (d ∣ (divstep st).f ∧ d ∣ (divstep st).g) ↔ (d ∣ st.f ∧ d ∣ st.g) := by
  unfold divstep
  split_ifs with ha hb
  · have hfg : 2 * ((st.g - st.f) / 2) = st.g - st.f := by omega
    constructor
    · rintro ⟨hdg, hdh⟩
      have hdiff : d ∣ st.g - st.f := hfg ▸ dvd_mul_of_dvd_right hdh 2
      have hdf : d ∣ st.f := by
        have : st.f = st.g - (st.g - st.f) := by ring
        rw [this]
        exact dvd_sub hdg hdiff
      exact ⟨hdf, hdg⟩
    · rintro ⟨hdf, hdg⟩
      have h2 : d ∣ 2 * ((st.g - st.f) / 2) := hfg.symm ▸ dvd_sub hdg hdf
      exact ⟨hdg, hd.dvd_of_dvd_mul_left h2⟩
  · have hfg : 2 * ((st.g + st.f) / 2) = st.g + st.f := by omega
    constructor
    · rintro ⟨hdf, hdh⟩
      have hsum : d ∣ st.g + st.f := hfg ▸ dvd_mul_of_dvd_right hdh 2
      have hdg : d ∣ st.g := by
        have : st.g = (st.g + st.f) - st.f := by ring
        rw [this]
        exact dvd_sub hsum hdf
      exact ⟨hdf, hdg⟩
    · rintro ⟨hdf, hdg⟩
      have h2 : d ∣ 2 * ((st.g + st.f) / 2) := hfg.symm ▸ dvd_add hdg hdf
      exact ⟨hdf, hd.dvd_of_dvd_mul_left h2⟩
  · have hg : 2 * (st.g / 2) = st.g := by omega
    constructor
    · rintro ⟨hdf, hdh⟩
      exact ⟨hdf, hg ▸ dvd_mul_of_dvd_right hdh 2⟩
    · rintro ⟨hdf, hdg⟩
      have h2 : d ∣ 2 * (st.g / 2) := hg.symm ▸ hdg
      exact ⟨hdf, hd.dvd_of_dvd_mul_left h2⟩

/-- **Odd-Divisor Preservation (`k` Steps)**:
After any fixed number `k` of `divstep` iterations from odd `f₀`, the set of odd common
divisors of `(f_k, g_k)` equals the exact set of odd common divisors of `(f₀, g₀)`. -/
theorem divstepRun_preserves_odd_dvd (f₀ g₀ d : ℤ) (hf₀ : f₀ % 2 ≠ 0) (hd : IsCoprime d 2)
    (k : ℕ) :
    (d ∣ (divstepRun f₀ g₀ k).f ∧ d ∣ (divstepRun f₀ g₀ k).g) ↔ (d ∣ f₀ ∧ d ∣ g₀) := by
  induction k with
  | zero => simp [divstepRun, divstepInit]
  | succ m ih =>
    have hfm : (divstepRun f₀ g₀ m).f % 2 ≠ 0 := (divstepRun_invariants f₀ g₀ hf₀ m).1
    exact (divstep_preserves_odd_dvd (divstepRun f₀ g₀ m) d hfm hd).trans ih

/-- **Constant-Time Modular Inverse Extraction for `NUDUPL`**:
When a fixed `k`-step `divstepRun f₀ g₀ k` terminates with `f_k = s` (`s ∈ {-1, 1}`),
multiplying `v_k` by the fixed precomputed inverse `inv2k` (`inv2k * 2^k ≡ 1 [ZMOD f₀]`)
and sign `s` yields `(s * inv2k * v_k) * g₀ ≡ 1 [ZMOD f₀]`. -/
theorem divstep_extract_mod_inv (f₀ g₀ inv2k s : ℤ) (k : ℕ)
    (hf₀ : f₀ % 2 ≠ 0) (hs : s ^ 2 = 1)
    (hterm : (divstepRun f₀ g₀ k).f = s)
    (hinv : inv2k * 2 ^ k ≡ 1 [ZMOD f₀]) :
    (s * inv2k * (divstepRun f₀ g₀ k).v) * g₀ ≡ 1 [ZMOD f₀] := by
  set st := divstepRun f₀ g₀ k
  have hbez := (divstepRun_invariants f₀ g₀ hf₀ k).2.1
  change st.u * f₀ + st.v * g₀ = 2 ^ k * st.f at hbez
  rw [hterm] at hbez
  have hvg : st.v * g₀ ≡ 2 ^ k * s [ZMOD f₀] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨st.u, ?_⟩
    linarith
  have hmul : (s * inv2k) * (st.v * g₀) ≡ (s * inv2k) * (2 ^ k * s) [ZMOD f₀] :=
    hvg.mul_left (s * inv2k)
  have hrhs : (s * inv2k) * (2 ^ k * s) = s ^ 2 * (inv2k * 2 ^ k) := by ring
  have hlhs : (s * inv2k) * (st.v * g₀) = (s * inv2k * st.v) * g₀ := by ring
  rw [hlhs, hrhs, hs, one_mul] at hmul
  exact hmul.trans hinv

/-- Iterate `divstep` for `k` steps starting from arbitrary initial `delta` and identity matrix. -/
def divstepRunFrom (delta f₀ g₀ : ℤ) : ℕ → DivstepState
  | 0 => ⟨delta, f₀, g₀, 1, 0, 0, 1⟩
  | k + 1 => divstep (divstepRunFrom delta f₀ g₀ k)

/-- **Full Induction Invariant of `divstepRunFrom`** (arbitrary starting `δ`):
Used for recursive `jumpdivsteps` blocks whose second half starts at the intermediate `δ₁`. -/
theorem divstepRunFrom_invariants (delta f₀ g₀ : ℤ) (hf₀ : f₀ % 2 ≠ 0) (k : ℕ) :
    let st := divstepRunFrom delta f₀ g₀ k
    st.f % 2 ≠ 0 ∧
    st.u * f₀ + st.v * g₀ = 2 ^ k * st.f ∧
    st.q * f₀ + st.r * g₀ = 2 ^ k * st.g ∧
    st.u * st.r - st.v * st.q = 2 ^ k := by
  induction k with
  | zero =>
    simp [divstepRunFrom, hf₀]
  | succ m ih =>
    rcases ih with ⟨hf, h1, h2, hdet⟩
    have hbez := divstep_step_bezout (divstepRunFrom delta f₀ g₀ m) f₀ g₀ m hf h1 h2
    refine ⟨divstep_preserves_f_odd _ hf, hbez.1, hbez.2, ?_⟩
    change (divstep (divstepRunFrom delta f₀ g₀ m)).u *
        (divstep (divstepRunFrom delta f₀ g₀ m)).r -
      (divstep (divstepRunFrom delta f₀ g₀ m)).v *
        (divstep (divstepRunFrom delta f₀ g₀ m)).q = 2 ^ (m + 1)
    rw [divstep_step_det, hdet, pow_succ]
    ring

/-- **Recursive `jumpdivsteps` Matrix Composition**:
If transition matrix `T₁ = [[u₁, v₁], [q₁, r₁]]` advances `(f₀, g₀)` to `(f₁, g₁)` with
scale `2^j₁` and `T₂ = [[u₂, v₂], [q₂, r₂]]` advances `(f₁, g₁)` to `(f₂, g₂)` with scale
`2^j₂`, then the product matrix `T₂ · T₁` advances `(f₀, g₀)` directly to `(f₂, g₂)` with
exact scale `2^(j₁ + j₂)` and determinant `2^(j₁ + j₂)`. -/
theorem jumpdivsteps_matrix_compose
    (f₀ g₀ f₁ g₁ f₂ g₂ u₁ v₁ q₁ r₁ u₂ v₂ q₂ r₂ : ℤ) (j₁ j₂ : ℕ)
    (h1f : u₁ * f₀ + v₁ * g₀ = 2 ^ j₁ * f₁)
    (h1g : q₁ * f₀ + r₁ * g₀ = 2 ^ j₁ * g₁)
    (h1d : u₁ * r₁ - v₁ * q₁ = 2 ^ j₁)
    (h2f : u₂ * f₁ + v₂ * g₁ = 2 ^ j₂ * f₂)
    (h2g : q₂ * f₁ + r₂ * g₁ = 2 ^ j₂ * g₂)
    (h2d : u₂ * r₂ - v₂ * q₂ = 2 ^ j₂) :
    let u := u₂ * u₁ + v₂ * q₁
    let v := u₂ * v₁ + v₂ * r₁
    let q := q₂ * u₁ + r₂ * q₁
    let r := q₂ * v₁ + r₂ * r₁
    u * f₀ + v * g₀ = 2 ^ (j₁ + j₂) * f₂ ∧
    q * f₀ + r * g₀ = 2 ^ (j₁ + j₂) * g₂ ∧
    u * r - v * q = 2 ^ (j₁ + j₂) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (u₂ * u₁ + v₂ * q₁) * f₀ + (u₂ * v₁ + v₂ * r₁) * g₀
        = u₂ * (u₁ * f₀ + v₁ * g₀) + v₂ * (q₁ * f₀ + r₁ * g₀) := by ring
      _ = u₂ * (2 ^ j₁ * f₁) + v₂ * (2 ^ j₁ * g₁) := by rw [h1f, h1g]
      _ = 2 ^ j₁ * (u₂ * f₁ + v₂ * g₁) := by ring
      _ = 2 ^ j₁ * (2 ^ j₂ * f₂) := by rw [h2f]
      _ = 2 ^ (j₁ + j₂) * f₂ := by rw [pow_add]; ring
  · calc (q₂ * u₁ + r₂ * q₁) * f₀ + (q₂ * v₁ + r₂ * r₁) * g₀
        = q₂ * (u₁ * f₀ + v₁ * g₀) + r₂ * (q₁ * f₀ + r₁ * g₀) := by ring
      _ = q₂ * (2 ^ j₁ * f₁) + r₂ * (2 ^ j₁ * g₁) := by rw [h1f, h1g]
      _ = 2 ^ j₁ * (q₂ * f₁ + r₂ * g₁) := by ring
      _ = 2 ^ j₁ * (2 ^ j₂ * g₂) := by rw [h2g]
      _ = 2 ^ (j₁ + j₂) * g₂ := by rw [pow_add]; ring
  · calc (u₂ * u₁ + v₂ * q₁) * (q₂ * v₁ + r₂ * r₁) -
          (u₂ * v₁ + v₂ * r₁) * (q₂ * u₁ + r₂ * q₁)
        = (u₂ * r₂ - v₂ * q₂) * (u₁ * r₁ - v₁ * q₁) := by ring
      _ = 2 ^ j₂ * 2 ^ j₁ := by rw [h2d, h1d]
      _ = 2 ^ (j₁ + j₂) := by rw [pow_add]; ring

private theorem modEq_div_two_of_modEq_two_pow {a b : ℤ} {k : ℕ}
    (ha : 2 * (a / 2) = a) (hb : 2 * (b / 2) = b)
    (h : a ≡ b [ZMOD 2 ^ (k + 1)]) :
    a / 2 ≡ b / 2 [ZMOD 2 ^ k] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rcases h with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  rw [hpow] at hc
  linarith

private theorem mod_two_eq_of_modEq_two_pow_succ {a b : ℤ} {k : ℕ}
    (h : a ≡ b [ZMOD 2 ^ (k + 1)]) : a % 2 = b % 2 := by
  have hdvd : (2 : ℤ) ∣ 2 ^ (k + 1) := ⟨2 ^ k, by rw [pow_succ]; ring⟩
  exact h.of_dvd hdvd

private theorem modEq_two_pow_of_succ {a b : ℤ} {k : ℕ}
    (h : a ≡ b [ZMOD 2 ^ (k + 1)]) : a ≡ b [ZMOD 2 ^ k] :=
  h.of_dvd ⟨2, by rw [pow_succ]⟩

/-- **Single-Step `2^(k+1)`-Locality of `divstep`**:
If two states have identical `delta`, identical Bézout matrices, odd `f`, and `(f, g)`
congruent modulo `2^(k + 1)`, then one `divstep` takes the exact same branch, leaves
`delta` and the Bézout matrix identical, and preserves congruence of `(f, g)` modulo `2^k`. -/
theorem divstep_step_mod_pow_two_locality (st₁ st₂ : DivstepState) (k : ℕ)
    (hd : st₁.delta = st₂.delta)
    (hf₁ : st₁.f % 2 ≠ 0)
    (hf : st₁.f ≡ st₂.f [ZMOD 2 ^ (k + 1)])
    (hg : st₁.g ≡ st₂.g [ZMOD 2 ^ (k + 1)])
    (hu : st₁.u = st₂.u) (hv : st₁.v = st₂.v)
    (hq : st₁.q = st₂.q) (hr : st₁.r = st₂.r) :
    (divstep st₁).delta = (divstep st₂).delta ∧
    (divstep st₁).f ≡ (divstep st₂).f [ZMOD 2 ^ k] ∧
    (divstep st₁).g ≡ (divstep st₂).g [ZMOD 2 ^ k] ∧
    (divstep st₁).u = (divstep st₂).u ∧
    (divstep st₁).v = (divstep st₂).v ∧
    (divstep st₁).q = (divstep st₂).q ∧
    (divstep st₁).r = (divstep st₂).r := by
  have hfm : st₁.f % 2 = st₂.f % 2 := mod_two_eq_of_modEq_two_pow_succ hf
  have hgm : st₁.g % 2 = st₂.g % 2 := mod_two_eq_of_modEq_two_pow_succ hg
  unfold divstep
  rw [← hd, ← hgm]
  split_ifs with h1 h2
  · have hfg₁ : 2 * ((st₁.g - st₁.f) / 2) = st₁.g - st₁.f := by omega
    have hfg₂ : 2 * ((st₂.g - st₂.f) / 2) = st₂.g - st₂.f := by omega
    refine ⟨rfl, modEq_two_pow_of_succ hg,
      modEq_div_two_of_modEq_two_pow hfg₁ hfg₂ (hg.sub hf),
      by rw [hq], by rw [hr], by rw [hq, hu], by rw [hr, hv]⟩
  · have hfg₁ : 2 * ((st₁.g + st₁.f) / 2) = st₁.g + st₁.f := by omega
    have hfg₂ : 2 * ((st₂.g + st₂.f) / 2) = st₂.g + st₂.f := by omega
    refine ⟨rfl, modEq_two_pow_of_succ hf,
      modEq_div_two_of_modEq_two_pow hfg₁ hfg₂ (hg.add hf),
      by rw [hu], by rw [hv], by rw [hq, hu], by rw [hr, hv]⟩
  · have hg₁ : 2 * (st₁.g / 2) = st₁.g := by omega
    have hg₂ : 2 * (st₂.g / 2) = st₂.g := by omega
    refine ⟨rfl, modEq_two_pow_of_succ hf,
      modEq_div_two_of_modEq_two_pow hg₁ hg₂ hg,
      by rw [hu], by rw [hv], hq, hr⟩

/-- **Multi-Step `2^m`-Locality of `divstepRunFrom`**:
For any `j ≤ m`, running `j` divsteps on two inputs congruent modulo `2^m` produces the
exact same `delta` and exact same `2 × 2` transition matrix `(u, v, q, r)`, with final
`(f, g)` congruent modulo `2^(m - j)`. -/
theorem divstepRunFrom_mod_pow_two_locality (delta f₁ g₁ f₂ g₂ : ℤ) (j m : ℕ)
    (hjm : j ≤ m) (hf₁ : f₁ % 2 ≠ 0)
    (hf : f₁ ≡ f₂ [ZMOD 2 ^ m]) (hg : g₁ ≡ g₂ [ZMOD 2 ^ m]) :
    let st₁ := divstepRunFrom delta f₁ g₁ j
    let st₂ := divstepRunFrom delta f₂ g₂ j
    st₁.delta = st₂.delta ∧
    st₁.f ≡ st₂.f [ZMOD 2 ^ (m - j)] ∧
    st₁.g ≡ st₂.g [ZMOD 2 ^ (m - j)] ∧
    st₁.u = st₂.u ∧ st₁.v = st₂.v ∧ st₁.q = st₂.q ∧ st₁.r = st₂.r := by
  induction j with
  | zero =>
    simp [divstepRunFrom, hf, hg]
  | succ k ih =>
    have hkm : k ≤ m := Nat.le_of_succ_le hjm
    rcases ih hkm with ⟨hd, hfk, hgk, hu, hv, hq, hr⟩
    have hodd : (divstepRunFrom delta f₁ g₁ k).f % 2 ≠ 0 :=
      (divstepRunFrom_invariants delta f₁ g₁ hf₁ k).1
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [hsub] at hfk hgk
    exact divstep_step_mod_pow_two_locality
      (divstepRunFrom delta f₁ g₁ k) (divstepRunFrom delta f₂ g₂ k) (m - (k + 1))
      hd hodd hfk hgk hu hv hq hr

/-- **`jumpdivsteps` `j`-Bit Truncation Soundness**:
Truncating `(f₀, g₀)` modulo `2^j` before running a `j`-step block produces the exact
same final `delta` and exact same `2 × 2` Bézout transition matrix `(u, v, q, r)` as
running on full-width `(f₀, g₀)`. -/
theorem jumpdivsteps_truncation_sound (delta f₀ g₀ : ℤ) (j : ℕ) (hf₀ : f₀ % 2 ≠ 0) :
    let stFull := divstepRunFrom delta f₀ g₀ j
    let stTrunc := divstepRunFrom delta (f₀ % 2 ^ j) (g₀ % 2 ^ j) j
    stFull.delta = stTrunc.delta ∧
    stFull.u = stTrunc.u ∧ stFull.v = stTrunc.v ∧
    stFull.q = stTrunc.q ∧ stFull.r = stTrunc.r := by
  have hf : f₀ ≡ f₀ % 2 ^ j [ZMOD 2 ^ j] := (Int.mod_modEq f₀ (2 ^ j)).symm
  have hg : g₀ ≡ g₀ % 2 ^ j [ZMOD 2 ^ j] := (Int.mod_modEq g₀ (2 ^ j)).symm
  rcases divstepRunFrom_mod_pow_two_locality delta f₀ g₀ (f₀ % 2 ^ j) (g₀ % 2 ^ j)
    j j le_rfl hf₀ hf hg with ⟨hd, _, _, hu, hv, hq, hr⟩
  exact ⟨hd, hu, hv, hq, hr⟩

/-- **Reversible Gate-Count Crossover Condition (`CG-Regev` vs. Mod-`N` Regev)**:
Because `CG-Regev` requires half as many total squarings (`S_CG = S_Reg / 2`), its total
Toffoli count `S_CG · C_NUDUPL` strictly beats mod-`N` Regev's `S_Reg · C_ModMul` if and
only if the half-width `NUDUPL` step costs strictly less than `2 · C_ModMul`. -/
theorem cg_regev_gate_advantage_iff (S_Reg C_NUDUPL C_ModMul : ℝ) (hS : 0 < S_Reg) :
    (S_Reg / 2) * C_NUDUPL < S_Reg * C_ModMul ↔ C_NUDUPL < 2 * C_ModMul := by
  constructor <;> intro h <;> nlinarith

end DivstepCircuit
end ClassGroupRegev
