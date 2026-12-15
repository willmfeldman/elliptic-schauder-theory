/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Common.Absorption
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The Bombieri–Giusti lemma

`BasicElliptic.bombieri_giusti` is the abstract lemma of Bombieri and Giusti (1972), in the form of
Saloff-Coste, *Aspects of Sobolev-type inequalities*, Lemma 2.2.6. Let `(X, μ)` be a measure space
and `U σ` (`θ ≤ σ ≤ 1`) a nondecreasing family of measurable sets with `μ (U 1) < ∞`. Let `f > 0`
on `U 1` be bounded above there, and suppose, for constants `γ > 0`, `C ≥ 1`, `α₀ > 0`:

1. `f x ^ α ≤ C (σ - σ')^{-γ} μ(U 1)⁻¹ ∫_{U σ} f^α` for `θ ≤ σ' < σ ≤ 1`, `0 < α ≤ α₀`,
   `x ∈ U σ'` (a reverse Hölder inequality for all small exponents);
2. `μ {x ∈ U 1 | s < log f x} ≤ C μ(U 1) / s` for all `s > 0` (a weak `L¹` bound on `log f`).

Then `f ≤ bgConst θ γ C α₀` on `U θ`. The constant depends only on `θ, γ, C, α₀`; the upper bound
on `f` is qualitative (it makes the suprema below finite).

## Proof

Let `ψ σ = sup_{U σ} max (log f) 0`. Fix `θ ≤ σ' < σ ≤ 1`, put `t = (σ - σ')^{-γ} ≥ 1` and
`P = ψ σ`. If `P < 8 C³ t²` then `ψ σ' ≤ ψ σ ≤ (3/4) P + 2 C³ t²`. Otherwise split `∫_{U σ} f^α`
over `{log f > P/2}`, whose measure is at most `2 C μ(U 1) / P` by (2), and its complement:
`μ(U 1)⁻¹ ∫_{U σ} f^α ≤ e^{αP/2} + e^{αP} 2C/P`. With `α = min α₀ ((2/P) log (P/(2C)))` the second
term is at most the first, so (1) gives `log f x ≤ P/2 + log (2 C t) / α ≤ (3/4) P + (2C/α₀) t²`
on `U σ'`. Hence `ψ σ' ≤ (3/4) ψ σ + (2C/α₀ + 2C³) (σ - σ')^{-2γ}`, and the absorption lemma
`le_of_absorption_shift` on `[θ, 1]` bounds `ψ θ`.

No measurability of `f` is needed: the Bochner integral of a non-integrable function is `0`, and the
upper bound for `∫_{U σ} f^α` is by comparison with an integrable function (the sublevel set is
replaced by a measurable hull).

## References

* E. Bombieri, E. Giusti, *Harnack's inequality for elliptic differential equations on minimal
  surfaces*, Invent. Math. 15 (1972), 24–46.
* J. Moser, *On a pointwise estimate for parabolic differential equations*, Comm. Pure Appl. Math.
  24 (1971), 727–740.
* L. Saloff-Coste, *Aspects of Sobolev-type inequalities*, LMS Lecture Note Series 289, Cambridge
  University Press, 2002, Lemma 2.2.6.
-/

public section

open MeasureTheory Set

namespace BasicElliptic

/-- The constant of the Bombieri–Giusti lemma `bombieri_giusti`; it depends only on
`θ, γ, C, α₀`. -/
noncomputable def bgConst (θ γ C α₀ : ℝ) : ℝ :=
  Real.exp (absorbConst (3 / 4) (2 * γ) * ((2 * C / α₀ + 2 * C ^ 3) * (2 * (1 - θ)) ^ (-(2 * γ))))

theorem bgConst_pos (θ γ C α₀ : ℝ) : 0 < bgConst θ γ C α₀ := Real.exp_pos _

/-- The elementary step: if `α v ≤ log (C t (e^{αP/2} + e^{αP} 2C/P))` for all `0 < α ≤ α₀` and
`P ≥ 8 C³ t²`, then `v ≤ (3/4) P + (2C/α₀) t²`. -/
private theorem bg_real_step {P t C α₀ v : ℝ} (ht : 1 ≤ t) (hC : 1 ≤ C) (hα₀ : 0 < α₀)
    (hP : 8 * C ^ 3 * t ^ 2 ≤ P)
    (hv : ∀ α, 0 < α → α ≤ α₀ →
      α * v ≤ Real.log (C * t * (Real.exp (P / 2 * α) + Real.exp (P * α) * (2 * C / P)))) :
    v ≤ 3 / 4 * P + 2 * C / α₀ * t ^ 2 := by
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < t := by linarith
  have h8 : 8 ≤ 8 * C ^ 3 * t ^ 2 := by
    have : 1 ≤ C ^ 3 := one_le_pow₀ hC
    have : 1 ≤ t ^ 2 := one_le_pow₀ ht
    nlinarith
  have hP0 : 0 < P := by linarith
  set R : ℝ := P / (2 * C) with hR
  -- `R ≥ (2 C t)²`
  have hRsq : (2 * C * t) ^ 2 ≤ R := by
    rw [hR, le_div_iff₀ (by positivity)]; nlinarith
  have h2Ct : 1 ≤ 2 * C * t := by nlinarith
  have hR1 : 1 < R := by nlinarith
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  set L : ℝ := Real.log (2 * C * t) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg h2Ct
  have h2L : 2 * L ≤ Real.log R := by
    rw [hL, ← Real.log_rpow (by positivity), Real.rpow_two]
    exact Real.log_le_log (by positivity) hRsq
  set β : ℝ := 2 / P * Real.log R with hβ
  have hβ0 : 0 < β := by positivity
  set α : ℝ := min α₀ β with hα
  have hα0 : 0 < α := lt_min hα₀ hβ0
  have hαβ : α ≤ β := min_le_right _ _
  set a : ℝ := Real.exp (P / 2 * α) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have haR : a ≤ R := by
    rw [ha, ← Real.exp_log (by linarith : 0 < R)]
    apply Real.exp_le_exp.2
    have : P / 2 * α ≤ P / 2 * β := mul_le_mul_of_nonneg_left hαβ (by positivity)
    calc P / 2 * α ≤ P / 2 * β := this
      _ = Real.log R := by rw [hβ]; field_simp
  have hb : Real.exp (P * α) = a * a := by rw [ha, ← Real.exp_add]; ring_nf
  have hsum : Real.exp (P / 2 * α) + Real.exp (P * α) * (2 * C / P) ≤ 2 * a := by
    rw [hb, ← ha]
    have : a * (2 * C / P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP0]
      have : a * (2 * C) ≤ R * (2 * C) := mul_le_mul_of_nonneg_right haR (by positivity)
      rw [hR, div_mul_cancel₀ _ (by positivity)] at this
      exact this
    nlinarith
  have hv' := hv α hα0 (min_le_left _ _)
  have hlog : Real.log (C * t * (Real.exp (P / 2 * α) + Real.exp (P * α) * (2 * C / P)))
      ≤ L + P / 2 * α := by
    have hpos : 0 < Real.exp (P / 2 * α) + Real.exp (P * α) * (2 * C / P) := by positivity
    calc Real.log (C * t * (Real.exp (P / 2 * α) + Real.exp (P * α) * (2 * C / P)))
        ≤ Real.log (C * t * (2 * a)) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = L + P / 2 * α := by
          rw [hL, show C * t * (2 * a) = 2 * C * t * a by ring,
            Real.log_mul (by positivity) ha0.ne', ha, Real.log_exp]
  -- `v ≤ P/2 + L/α`
  have hvα : v ≤ P / 2 + L / α := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hα0]
    nlinarith
  have hLα : L / α ≤ P / 4 + 2 * C / α₀ * t ^ 2 := by
    rcases min_choice α₀ β with h | h
    · rw [← hα] at h
      rw [h]
      have h1 : L ≤ 2 * C * t := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * C * t); rw [hL]; linarith
      have h2 : 2 * C * t ≤ 2 * C * t ^ 2 := by nlinarith
      have : L / α₀ ≤ 2 * C / α₀ * t ^ 2 := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hα₀.le
      linarith
    · rw [← hα] at h
      rw [h, hβ, div_le_iff₀ (by positivity)]
      have : 0 ≤ 2 * C / α₀ * t ^ 2 * (2 / P * Real.log R) := by positivity
      have : P / 4 * (2 / P * Real.log R) = Real.log R / 2 := by field_simp; ring
      nlinarith
  linarith

/-- The splitting estimate: on `S`, if `0 < f ≤ e^P`, then
`∫_S f^α ≤ e^{αP/2} μ(S) + e^{αP} μ {y ∈ S | P/2 < log f y}`. -/
private theorem setIntegral_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
    {f : X → ℝ} {α P : ℝ} (hS : MeasurableSet S) (hSfin : μ S ≠ ⊤) (hα : 0 ≤ α)
    (hf : ∀ y ∈ S, 0 < f y) (hfP : ∀ y ∈ S, Real.log (f y) ≤ P) :
    ∫ y in S, f y ^ α ∂μ ≤ Real.exp (P / 2 * α) * μ.real S
      + Real.exp (P * α) * μ.real {y | y ∈ S ∧ P / 2 < Real.log (f y)} := by
  set E₀ : Set X := {y | y ∈ S ∧ P / 2 < Real.log (f y)}
  set E : Set X := toMeasurable μ E₀
  have hE : MeasurableSet E := measurableSet_toMeasurable μ E₀
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSfin
  have hind : Integrable (fun y ↦ Real.exp (P * α) * E.indicator (1 : X → ℝ) y)
      (μ.restrict S) :=
    ((integrable_indicator_iff hE).2 (integrable_const (1 : ℝ)).integrableOn).const_mul _
  have hint : Integrable (fun y ↦ Real.exp (P / 2 * α) + Real.exp (P * α) * E.indicator 1 y)
      (μ.restrict S) :=
    (integrable_const _).add hind
  have hle : ∫ y in S, f y ^ α ∂μ ≤
      ∫ y in S, (Real.exp (P / 2 * α) + Real.exp (P * α) * E.indicator 1 y) ∂μ := by
    refine integral_mono_of_nonneg (ae_restrict_of_forall_mem hS fun y hy ↦
      Real.rpow_nonneg (hf y hy).le _) hint (ae_restrict_of_forall_mem hS fun y hy ↦ ?_)
    simp only
    rw [Real.rpow_def_of_pos (hf y hy)]
    by_cases hyE : y ∈ E
    · rw [indicator_of_mem hyE, Pi.one_apply, mul_one]
      have : Real.exp (Real.log (f y) * α) ≤ Real.exp (P * α) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (hfP y hy) hα)
      linarith [Real.exp_pos (P / 2 * α)]
    · rw [indicator_of_notMem hyE, mul_zero, add_zero]
      have hy0 : y ∉ E₀ := fun h ↦ hyE (subset_toMeasurable μ E₀ h)
      have : Real.log (f y) ≤ P / 2 := by
        by_contra h; exact hy0 ⟨hy, lt_of_not_ge h⟩
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this hα)
  refine hle.trans ?_
  rw [integral_add (integrable_const _) hind, integral_const, integral_const_mul,
    integral_indicator_one hE, smul_eq_mul, measureReal_restrict_apply_univ]
  have hE₀S : E₀ ⊆ S := fun y hy ↦ hy.1
  have hEfin : μ E ≠ ⊤ := by
    rw [measure_toMeasurable]; exact ne_top_of_le_ne_top hSfin (measure_mono hE₀S)
  have : (μ.restrict S).real E ≤ μ.real E₀ := by
    rw [measureReal_def, measureReal_def, ← measure_toMeasurable E₀]
    exact ENNReal.toReal_mono hEfin (Measure.restrict_apply_le _ _)
  nlinarith [Real.exp_pos (P * α), mul_comm (μ.real S) (Real.exp (P / 2 * α))]

/-- **Bombieri–Giusti lemma** (Bombieri–Giusti 1972; Moser 1971; Saloff-Coste, Lemma 2.2.6).
If `f > 0` is bounded above on `U 1`, satisfies the reverse Hölder inequality `hH1` for all small
exponents and the weak `L¹` bound `hH2` on `log f`, then `f ≤ bgConst θ γ C α₀` on `U θ`. -/
theorem bombieri_giusti {X : Type*} [MeasurableSpace X] {θ γ C α₀ : ℝ} (hθ : 0 ≤ θ)
    (hθ1 : θ < 1) (hγ : 0 < γ) (hC : 1 ≤ C) (hα₀ : 0 < α₀) (μ : Measure X) (U : ℝ → Set X)
    (f : X → ℝ)
    (hU : ∀ σ' σ, θ ≤ σ' → σ' ≤ σ → σ ≤ 1 → U σ' ⊆ U σ)
    (hUm : ∀ σ, θ ≤ σ → σ ≤ 1 → MeasurableSet (U σ)) (hμU : μ (U 1) < ⊤)
    (hfpos : ∀ x ∈ U 1, 0 < f x) (hfbdd : ∃ M, ∀ x ∈ U 1, f x ≤ M)
    (hH1 : ∀ σ' σ α, θ ≤ σ' → σ' < σ → σ ≤ 1 → 0 < α → α ≤ α₀ → ∀ x ∈ U σ',
      f x ^ α ≤ C * (σ - σ') ^ (-γ) * ((μ.real (U 1))⁻¹ * ∫ y in U σ, f y ^ α ∂μ))
    (hH2 : ∀ s, 0 < s → μ.real {x | x ∈ U 1 ∧ s < Real.log (f x)} ≤ C * μ.real (U 1) / s) :
    ∀ x ∈ U θ, f x ≤ bgConst θ γ C α₀ := by
  obtain ⟨M, hM⟩ := hfbdd
  have hC0 : 0 < C := by linarith
  have hsub1 : ∀ σ, θ ≤ σ → σ ≤ 1 → U σ ⊆ U 1 := fun σ h1 h2 ↦ hU σ 1 h1 h2 le_rfl
  -- `ψ σ = sup_{U σ} max (log f) 0`
  set S : ℝ → Set ℝ := fun σ ↦ insert 0 ((fun x ↦ Real.log (f x)) '' U σ) with hS
  set Q : ℝ → ℝ := fun σ ↦ sSup (S σ) with hQ
  have hSbdd : ∀ σ, θ ≤ σ → σ ≤ 1 → ∀ y ∈ S σ, y ≤ max 0 (Real.log M) := by
    rintro σ h1 h2 y (rfl | ⟨x, hx, rfl⟩)
    · exact le_max_left _ _
    · have hx1 := hsub1 σ h1 h2 hx
      exact (Real.log_le_log (hfpos x hx1) (hM x hx1)).trans (le_max_right _ _)
  have hSbdd' : ∀ σ, θ ≤ σ → σ ≤ 1 → BddAbove (S σ) := fun σ h1 h2 ↦ ⟨_, hSbdd σ h1 h2⟩
  have hQ0 : ∀ σ, θ ≤ σ → σ ≤ 1 → 0 ≤ Q σ := fun σ h1 h2 ↦
    le_csSup (hSbdd' σ h1 h2) (mem_insert _ _)
  have hlogQ : ∀ σ, θ ≤ σ → σ ≤ 1 → ∀ x ∈ U σ, Real.log (f x) ≤ Q σ := fun σ h1 h2 x hx ↦
    le_csSup (hSbdd' σ h1 h2) (mem_insert_of_mem _ (mem_image_of_mem _ hx))
  have hQle : ∀ σ, θ ≤ σ → σ ≤ 1 → ∀ b, 0 ≤ b → (∀ x ∈ U σ, Real.log (f x) ≤ b) → Q σ ≤ b := by
    rintro σ - - b hb hx
    refine csSup_le (insert_nonempty _ _) ?_
    rintro y (rfl | ⟨x, hx', rfl⟩)
    · exact hb
    · exact hx x hx'
  have hQmono : ∀ σ' σ, θ ≤ σ' → σ' ≤ σ → σ ≤ 1 → Q σ' ≤ Q σ := fun σ' σ h1 h2 h3 ↦
    hQle σ' h1 (h2.trans h3) _ (hQ0 σ (h1.trans h2) h3) fun x hx ↦
      hlogQ σ (h1.trans h2) h3 x (hU σ' σ h1 h2 h3 hx)
  set K : ℝ := 2 * C / α₀ + 2 * C ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  -- the one-step inequality
  have hstep : ∀ σ' σ, θ ≤ σ' → σ' < σ → σ ≤ 1 →
      Q σ' ≤ 3 / 4 * Q σ + K * (σ - σ') ^ (-(2 * γ)) + 0 := by
    intro σ' σ h1 h2 h3
    have hσθ : θ ≤ σ := h1.trans h2.le
    set h : ℝ := σ - σ' with hh
    have hh0 : 0 < h := by rw [hh]; linarith
    set t : ℝ := h ^ (-γ) with ht
    have ht1 : 1 ≤ t :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh0 (by rw [hh]; linarith) (by linarith)
    have ht2 : h ^ (-(2 * γ)) = t ^ 2 := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; congr 1; push_cast; ring
    rw [ht2, add_zero]
    set P : ℝ := Q σ with hP
    have hP0 : 0 ≤ P := hQ0 σ hσθ h3
    by_cases hsmall : P < 8 * C ^ 3 * t ^ 2
    · have := hQmono σ' σ h1 h2.le h3
      have : 0 ≤ 2 * C / α₀ * t ^ 2 := by positivity
      rw [hK]; nlinarith
    push Not at hsmall
    refine hQle σ' h1 (h2.le.trans h3) _ (by positivity) fun x hx ↦ ?_
    have hx1 : x ∈ U 1 := hsub1 σ' h1 (h2.le.trans h3) hx
    have hfx := hfpos x hx1
    have hP8 : 0 < P := by
      have : 0 < 8 * C ^ 3 * t ^ 2 := by positivity
      linarith
    have key := bg_real_step (v := Real.log (f x)) ht1 hC hα₀ hsmall ?_
    · have : 2 * C / α₀ * t ^ 2 ≤ K * t ^ 2 := by
        rw [hK]; nlinarith [pow_pos hC0 3, sq_nonneg t]
      linarith
    intro α hα0 hαα₀
    set m : ℝ := μ.real (U 1) with hm
    have hm0 : 0 ≤ m := measureReal_nonneg
    have hUσ : U σ ⊆ U 1 := hsub1 σ hσθ h3
    have hfinσ : μ (U σ) ≠ ⊤ := ne_top_of_le_ne_top hμU.ne (measure_mono hUσ)
    have hint := setIntegral_rpow_le (μ := μ) (P := P) (hUm σ hσθ h3) hfinσ hα0.le
      (fun y hy ↦ hfpos y (hUσ hy)) (fun y hy ↦ hlogQ σ hσθ h3 y hy)
    have hmσ : μ.real (U σ) ≤ m := measureReal_mono hUσ hμU.ne
    have hE : μ.real {y | y ∈ U σ ∧ P / 2 < Real.log (f y)} ≤ C * m / (P / 2) :=
      (measureReal_mono (s₁ := {y | y ∈ U σ ∧ P / 2 < Real.log (f y)})
        (s₂ := {y | y ∈ U 1 ∧ P / 2 < Real.log (f y)}) (fun y hy ↦ ⟨hUσ hy.1, hy.2⟩)
        (ne_top_of_le_ne_top hμU.ne (measure_mono fun y hy ↦ hy.1))).trans
        (hH2 (P / 2) (by positivity))
    have hCm : C * m / (P / 2) = m * (2 * C / P) := by field_simp
    rw [hCm] at hE
    set a := Real.exp (P / 2 * α)
    set b := Real.exp (P * α)
    have hint' : ∫ y in U σ, f y ^ α ∂μ ≤ m * (a + b * (2 * C / P)) := by
      have : 0 < a := Real.exp_pos _
      have : 0 < b := Real.exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left hE this.le]
    have hmean : m⁻¹ * ∫ y in U σ, f y ^ α ∂μ ≤ a + b * (2 * C / P) := by
      rcases hm0.eq_or_lt with hm0' | hm0'
      · rw [← hm0', inv_zero, zero_mul]; positivity
      · rw [inv_mul_le_iff₀ hm0']; exact hint'
    have h1x := hH1 σ' σ α h1 h2 h3 hα0 hαα₀ x hx
    rw [← hh, ← ht] at h1x
    have hfα : 0 < f x ^ α := Real.rpow_pos_of_pos hfx _
    rw [← Real.log_rpow hfx]
    refine Real.log_le_log hfα (h1x.trans ?_)
    exact mul_le_mul_of_nonneg_left hmean (by positivity)
  -- absorption on `[θ, 1]`
  have habs := le_of_absorption_shift (Q := Q) (s := θ) (T := 1) (θ := 3 / 4) (γ := 2 * γ)
    (A := K) (B := 0) (by norm_num) (by norm_num) (by positivity) hθ1 hK0 le_rfl
    (fun ρ ρ' h1 h2 h3 ↦ hstep ρ ρ' h1 h2 h3)
    ⟨max 0 (Real.log M), by
      rintro _ ⟨σ, hσ, rfl⟩
      exact csSup_le (insert_nonempty _ _) (hSbdd σ hσ.1 hσ.2)⟩
    (fun ρ hρ ↦ hQ0 ρ hρ.1 hρ.2)
  rw [add_zero] at habs
  intro x hx
  have hx1 : x ∈ U 1 := hsub1 θ le_rfl hθ1.le hx
  rw [← Real.exp_log (hfpos x hx1), bgConst]
  exact Real.exp_le_exp.2 ((hlogQ θ le_rfl hθ1.le x hx).trans habs)

end BasicElliptic
