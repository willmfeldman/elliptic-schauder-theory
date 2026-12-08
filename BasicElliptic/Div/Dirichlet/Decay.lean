/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Boundary.Decay
public import BasicElliptic.Div.Boundary.Class
public import BasicElliptic.Div.Dirichlet.Basic
public import BasicElliptic.Div.Dirichlet.Reflection
import BasicElliptic.Div.Interior.LocalHolder
import BasicElliptic.Normalize.Cholesky
import BasicElliptic.Normalize.ChangeOfVariables
import BasicElliptic.Normalize.HolderMap
import BasicElliptic.Campanato.Density
import BasicElliptic.Harmonic.Decay
import BasicElliptic.Common.BallMeasure
import BasicElliptic.Common.RealArith

/-!
# Campanato decay of `∇w` at a flat Dirichlet boundary point

`BasicElliptic.Div.campanato_decay_at_flat_point_dirichlet`: let `w` be a Dirichlet weak
solution on `halfBall ν x₀ δ` with zero boundary datum (`Div.IsDirichletSolOn ν a G f 0 x₀ δ w`)
and `x₀` on the flat part, `a` uniformly elliptic (`lam`, `Λ`) and `K_a`-Hölder (**not**
necessarily symmetric), `G` `K_G`-Hölder, `f` measurable with `|f| ≤ M_f`, and `‖∇w‖ ≤ M₀`
(`∇w` the within-gradient). Then for every `S ⊆ halfSpace ν` and `0 < ρ ≤ √(lam/Λ) δ`

`∫_{B_ρ(x₀) ∩ S} ‖∇w - (∇w)_{B_ρ(x₀) ∩ S}‖²`
  `≤ C ρ^{d+2α} (M₀² δ^{-2α} + K_a² M₀² + K_G² + M_f² δ^{2-2α})`

with `C = C(E, α, lam, Λ)`. Unlike the conormal case (`Div.campanato_decay_at_flat_point`) there
is no `‖G(x₀)‖` term: a constant field drops out of the Dirichlet identity.

* `BasicElliptic.Div.dirichletClass E`: the Dirichlet problem with zero datum as a
  `Div.HalfBallSolClass`.
* `BasicElliptic.Div.exists_flatDecay_dirichletClass`: its flat Campanato decay `Div.FlatDecay`.

## Proof

1. **Normalize** by the symmetric part: `M M† = sym a(x₀)`, `⟪M z, ν⟫ = m ⟪z, ν⟫`
   (`exists_halfSpace_sqrt_symPart`); `w̃ = w(x₀ + M ·)` is a Dirichlet solution on
   `halfBall ν 0 R̃`, `R̃ = δ/√Λ` (`IsDirichletSolOn.comp_affine`), with `ã(0) = 1 + K`, `K` skew.
2. **Subtract** `G̃(0)` (`IsDirichletSolOn.sub_const`); the solution is unchanged.
3. **Odd reflection** (`IsDirichletSolOn.oddReflect`): a weak solution on the full ball with
   weakly curl-free gradient field `F̌` (`isWeakCurlFree_oddReflectField`), coefficient
   `reflectCoeff ν ã` within `K_a √Λ^α / lam · |y|^α` of `1 + K_s`,
   `K_s = reflectCoeff ν (fun _ ↦ K)`, and field `oddReflectField ν (G̃ - G̃(0))` Hölder at `0`
   with value `0`.
4. **Decay**: `campanato_decay_at_point_skewField`, the vanishing hypothesis being
   `setIntegral_inner_reflectCoeff_skew_eq_zero`, with `ψ(R̃) ≤ ‖F̌‖_∞² |B_R̃|`; then the algebra
   `gradCampanato_raw_bound_le`.
5. **Transfer back** with `flat_decay_transfer`, shift `q = 0`.

## References

* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, Pisa, 2012. (GM)
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.

## Provenance

New (W. M. Feldman).
-/

open MeasureTheory Metric Set Filter RealInnerProductSpace InnerProductSpace Module
open scoped Gradient NNReal

public section

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The reflected constant coefficient `1 + K` is `1 + reflectCoeff ν (fun _ ↦ K)`. -/
theorem reflectCoeff_one_add (ν : E) (K : E →L[ℝ] E) (y : E) :
    reflectCoeff ν (fun _ ↦ 1 + K) y = 1 + reflectCoeff ν (fun _ ↦ K) y := by
  by_cases h : 0 ≤ ⟪y, ν⟫
  · simp only [reflectCoeff, h, ite_true]
  · simp only [reflectCoeff, h, ite_false]
    ext v
    simp

private instance isFiniteMeasure_restrict_ball_dirichlet (x : E) (r : ℝ) :
    IsFiniteMeasure (volume.restrict (ball x r)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

variable (E) in
/-- **Campanato decay of `∇w` at a flat Dirichlet boundary point** (GM).
There is `C = C(E, α, lam, Λ) ≥ 0` such that, for a Dirichlet solution `w` with zero datum on
`halfBall ν x₀ δ` with `x₀` on the flat part, `a` uniformly elliptic (`lam`, `Λ`) and
`K_a`-Hölder (no symmetry), `G` `K_G`-Hölder, `f` measurable with `|f| ≤ M_f`, and
`‖∇w‖ ≤ M₀` on the half ball: for every `S ⊆ halfSpace ν` and `0 < ρ ≤ √(lam/Λ) δ`,

`∫_{B_ρ(x₀) ∩ S} ‖∇w - (∇w)_{B_ρ(x₀) ∩ S}‖²`
  `≤ C ρ^{d+2α} (M₀² δ^{-2α} + K_a² M₀² + K_G² + M_f² δ^{2-2α})`.

See the module docstring for the proof. -/
theorem campanato_decay_at_flat_point_dirichlet {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Λ : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν x₀ : E) (Ka KG : ℝ≥0) (Mf M₀ δ : ℝ) (a : E → E →L[ℝ] E)
      (G : E → E) (f : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → x₀ ∈ flatPart ν → 0 < δ →
      IsUniformlyElliptic lam Λ a (halfBall ν x₀ δ) →
      HolderOnWith Ka α a (halfBall ν x₀ δ) → HolderOnWith KG α G (halfBall ν x₀ δ) →
      AEStronglyMeasurable f (volume.restrict (halfBall ν x₀ δ)) →
      (∀ y ∈ halfBall ν x₀ δ, |f y| ≤ Mf) → IsDirichletSolOn ν a G f 0 x₀ δ w →
      (∀ y ∈ halfBall ν x₀ δ, ‖gradientWithin w (halfBall ν x₀ δ) y‖ ≤ M₀) →
      ∀ (S : Set E), S ⊆ halfSpace ν → ∀ ρ : ℝ, 0 < ρ → ρ ≤ √(lam / Λ) * δ →
        ∫ y in ball x₀ ρ ∩ S, ‖gradientWithin w (halfBall ν x₀ δ) y -
            ⨍ z in ball x₀ ρ ∩ S, gradientWithin w (halfBall ν x₀ δ) z‖ ^ 2 ≤
          C * ρ ^ ((finrank ℝ E : ℝ) + 2 * α) *
            (M₀ ^ 2 * δ ^ (-(2 * (α : ℝ))) + (Ka : ℝ) ^ 2 * M₀ ^ 2 +
              (KG : ℝ) ^ 2 + Mf ^ 2 * δ ^ (2 - 2 * (α : ℝ))) := by
  obtain ⟨Cd, hCd, hdec⟩ := campanato_decay_at_point_skewField E (α := (α : ℝ))
    (by exact_mod_cast hα) (by exact_mod_cast hα1)
  set s := √Λ with hsdef
  set l := √lam with hldef
  set d := finrank ℝ E
  set b : ℝ := (d : ℝ) + 2 * α with hb
  have hl : 0 < l := Real.sqrt_pos.2 hlam
  set Q := gradCampanatoCoeff (unitBallVolume E) s l α
  have hQ : 0 ≤ Q := gradCampanatoCoeff_nonneg unitBallVolume_pos.le (Real.sqrt_nonneg _)
  refine ⟨s ^ d / lam * Cd * l ^ (-b) * Q, by
    have := Real.rpow_nonneg hl.le (-b); have := Real.sqrt_nonneg Λ; positivity, ?_⟩
  intro ν x₀ Ka KG Mf M₀ δ a G f w hν hx₀ hδ hell ha hG hfm hfb hw hM₀ S hS ρ hρ hρδ
  have hx₀ : ⟪x₀, ν⟫ = 0 := hx₀
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν
  have : Nontrivial E := ⟨⟨ν, 0, hν0⟩⟩
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  have hx₀B : x₀ ∈ halfBall ν x₀ δ := ⟨mem_closedBall_self hδ.le, mem_halfSpace.2 hx₀.ge⟩
  have hlamΛ : lam ≤ Λ := lam_le_of_isUniformlyElliptic hell hx₀B
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  have hs : 0 < s := Real.sqrt_pos.2 hΛ
  -- normalize by the symmetric part
  obtain ⟨M, -, ⟨m, hm1, -, hMν⟩, hMn, hMn', hdecomp, hskew⟩ :=
    exists_halfSpace_sqrt_symPart hν hlam (hell x₀ hx₀B).1 (hell x₀ hx₀B).2
  set Kk : E →L[ℝ] E := (M.symm : E →L[ℝ] E) ∘L skewPart (a x₀) ∘L
    ContinuousLinearMap.adjoint (M.symm : E →L[ℝ] E) with hKk
  have hm : 0 < m := hl.trans_le hm1
  set R := δ / s with hR
  have hR0 : 0 < R := div_pos hδ hs
  have hMR : ‖(M : E →L[ℝ] E)‖ * R ≤ δ := by
    calc ‖(M : E →L[ℝ] E)‖ * R ≤ s * R := mul_le_mul_of_nonneg_right hMn hR0.le
      _ = δ := by rw [hR]; field_simp
  set T : E → E := fun z ↦ x₀ + M z with hT
  set adjM := ContinuousLinearMap.adjoint (M : E →L[ℝ] E) with hadjMdef
  set adjMi := ContinuousLinearMap.adjoint (M.symm : E →L[ℝ] E) with hadjMidef
  have hadjM : ‖adjM‖ ≤ s := by
    rw [show ‖adjM‖ = ‖(M : E →L[ℝ] E)‖ from LinearIsometryEquiv.norm_map _ _]; exact hMn
  have hadjMi : ‖adjMi‖ ≤ 1 / l := by
    rw [show ‖adjMi‖ = ‖(M.symm : E →L[ℝ] E)‖ from LinearIsometryEquiv.norm_map _ _]
    exact hMn'
  have hdistT : ∀ z, dist (T z) x₀ ≤ s * dist z 0 := fun z ↦ by
    rw [dist_eq_norm, dist_zero_right, hT]
    simp only [add_sub_cancel_left]
    exact ((M : E →L[ℝ] E).le_opNorm z).trans (mul_le_mul_of_nonneg_right hMn (norm_nonneg _))
  set Bt := halfBall ν (0 : E) R with hBt
  have hTB : ∀ z ∈ Bt, T z ∈ halfBall ν x₀ δ := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall]
      calc dist (T z) x₀ ≤ s * dist z 0 := hdistT z
        _ ≤ s * R := mul_le_mul_of_nonneg_left (mem_closedBall.1 hz.1) hs.le
        _ = δ := by rw [hR]; field_simp
    · rw [mem_halfSpace, hT, inner_affine_eq hx₀ hMν]
      exact mul_nonneg hm.le hz.2
  have hmapsT : MapsTo T Bt (halfBall ν x₀ δ) := hTB
  have hcontT : Continuous T := continuous_const.add M.continuous
  have haC : ContinuousOn a (halfBall ν x₀ δ) := ha.continuousOn hα
  have hGC : ContinuousOn G (halfBall ν x₀ δ) := hG.continuousOn hα
  -- the transported problem
  set at' : E → E →L[ℝ] E :=
    fun z ↦ (M.symm : E →L[ℝ] E) ∘L a (x₀ + M z) ∘L adjMi with hat'
  set Gt : E → E := fun z ↦ M.symm (G (x₀ + M z)) with hGt
  set ft : E → ℝ := fun z ↦ f (x₀ + M z) with hft
  set wt : E → ℝ := fun z ↦ w (x₀ + M z) with hwt
  have hwT : IsDirichletSolOn ν at' Gt ft 0 0 R wt :=
    hw.comp_affine hν hx₀ hδ hm hMν hR0 hMR
  have hatC : ContinuousOn at' Bt :=
    continuousOn_const.clm_comp ((haC.comp hcontT.continuousOn hmapsT).clm_comp
      continuousOn_const)
  have hGtC : ContinuousOn Gt Bt :=
    (M.symm : E →L[ℝ] E).continuous.comp_continuousOn (hGC.comp hcontT.continuousOn hmapsT)
  have hat0 : at' 0 = 1 + Kk := by
    rw [hat']
    simp only [map_zero, add_zero]
    exact hdecomp
  have hatH : ∀ z ∈ Bt, ‖at' z - at' 0‖ ≤ Ka * s ^ (α : ℝ) / l ^ 2 * dist z 0 ^ (α : ℝ) :=
    fun z hz ↦ by
    rw [hat']
    simp only [map_zero, add_zero]
    refine (norm_comp_comp_sub_le _ _ _ _).trans ?_
    have h1 : ‖a (x₀ + M z) - a x₀‖ ≤ Ka * (s ^ (α : ℝ) * dist z 0 ^ (α : ℝ)) := by
      rw [← dist_eq_norm]
      refine (ha.dist_le (hTB z hz) hx₀B).trans (mul_le_mul_of_nonneg_left ?_ Ka.2)
      rw [← Real.mul_rpow hs.le dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (hdistT z) α.2
    calc ‖(M.symm : E →L[ℝ] E)‖ * ‖adjMi‖ * ‖a (x₀ + M z) - a x₀‖
        ≤ 1 / l * (1 / l) * (Ka * (s ^ (α : ℝ) * dist z 0 ^ (α : ℝ))) := by
          gcongr
      _ = _ := by field_simp
  have hGtH : ∀ z ∈ Bt, ‖Gt z - Gt 0‖ ≤ KG * s ^ (α : ℝ) / l * dist z 0 ^ (α : ℝ) :=
    fun z hz ↦ by
    rw [hGt]
    simp only [map_zero, add_zero]
    rw [← map_sub]
    have h1 : ‖G (x₀ + M z) - G x₀‖ ≤ KG * (s ^ (α : ℝ) * dist z 0 ^ (α : ℝ)) := by
      rw [← dist_eq_norm]
      refine (hG.dist_le (hTB z hz) hx₀B).trans (mul_le_mul_of_nonneg_left ?_ KG.2)
      rw [← Real.mul_rpow hs.le dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (hdistT z) α.2
    calc ‖M.symm (G (x₀ + M z) - G x₀)‖
        ≤ ‖(M.symm : E →L[ℝ] E)‖ * ‖G (x₀ + M z) - G x₀‖ :=
          (M.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ 1 / l * (KG * (s ^ (α : ℝ) * dist z 0 ^ (α : ℝ))) := by gcongr
      _ = _ := by field_simp
  have hftm : AEStronglyMeasurable ft (volume.restrict Bt) :=
    (aestronglyMeasurable_comp_affine M x₀ hfm).mono_measure
      (Measure.restrict_mono (show Bt ⊆ T ⁻¹' halfBall ν x₀ δ from hTB) le_rfl)
  have hftb : ∀ z ∈ Bt, |ft z| ≤ Mf := fun z hz ↦ hfb _ (hTB z hz)
  -- the transported gradient
  have hgT : ∀ z ∈ Bt, gradientWithin wt Bt z =
      adjM (gradientWithin w (halfBall ν x₀ δ) (T z)) := fun z hz ↦
    gradientWithin_comp_affine_halfBall hν hR0 hw.1 hTB hz
  have hN : ∀ z ∈ Bt, ‖gradientWithin wt Bt z‖ ≤ s * M₀ := fun z hz ↦ by
    rw [hgT z hz]
    exact (adjM.le_opNorm _).trans (mul_le_mul hadjM (hM₀ _ (hTB z hz)) (norm_nonneg _) hs.le)
  -- subtract `G̃(0)` and reflect
  have hx0 : ⟪(0 : E), ν⟫ = 0 := inner_zero_left _
  have hBm : MeasurableSet Bt := measurableSet_halfBall ν 0 R
  have hBc : IsCompact Bt := isCompact_halfBall ν 0 R
  have hxR : -R < ⟪(0 : E), ν⟫ := by rw [hx0]; linarith
  set G' : E → E := fun y ↦ Gt y - Gt 0 with hG'def
  have hwT' : IsDirichletSolOn ν at' G' ft 0 0 R wt := hwT.sub_const hν (Gt 0)
  have hG'C : ContinuousOn G' Bt := hGtC.sub continuousOn_const
  have hw0 : ∀ y ∈ Bt ∩ flatPart ν, wt y = 0 := hwT.2.1
  obtain ⟨Λ', hΛ'⟩ := hBc.exists_bound_of_continuousOn hatC
  obtain ⟨MG', hMG'⟩ := hBc.exists_bound_of_continuousOn hG'C
  have hrefl := IsDirichletSolOn.oddReflect hν hR0 hx0 (hatC.aestronglyMeasurable hBm) hΛ'
    (hG'C.aestronglyMeasurable hBm) hMG' hftm hftb hwT'
  set F := oddReflectField ν (gradientWithin wt Bt) with hF
  have hcurl : IsWeakCurlFree F (ball 0 R) := isWeakCurlFree_oddReflectField hν hx0 hwT.1 hw0
  have hgc : ContinuousOn (gradientWithin wt Bt) Bt :=
    continuousOn_gradientWithin_halfBall hν hR0 hxR hwT.1
  have hFm : AEStronglyMeasurable F (volume.restrict (ball 0 R)) :=
    aestronglyMeasurable_oddReflectField hν hx0 (hgc.aestronglyMeasurable hBm)
  have hFb : ∀ y ∈ ball (0 : E) R, ‖F y‖ ≤ s * M₀ := norm_oddReflectField_le hν hx0 hN
  set Ks := reflectCoeff ν (fun _ ↦ Kk) with hKs
  have hKsm : AEStronglyMeasurable Ks (volume.restrict (ball 0 R)) :=
    aestronglyMeasurable_reflectCoeff hν hx0 aestronglyMeasurable_const
  have hKsM : ∀ y ∈ ball (0 : E) R, ‖Ks y‖ ≤ ‖Kk‖ :=
    norm_reflectCoeff_le hν hx0 fun _ _ ↦ le_rfl
  have hKs0 : ∀ φ : E → ℝ, IsSmoothTestFn (ball 0 R) φ →
      ∫ y in ball 0 R, ⟪Ks y (F y), ∇ φ y⟫ = 0 := fun φ hφ ↦
    setIntegral_inner_reflectCoeff_skew_eq_zero hν hR0 hx0 hwT.1 hw0 hskew hφ
  have ham : AEStronglyMeasurable (reflectCoeff ν at') (volume.restrict (ball 0 R)) :=
    aestronglyMeasurable_reflectCoeff hν hx0 (hatC.aestronglyMeasurable hBm)
  have hab : ∀ y ∈ ball (0 : E) R, ‖reflectCoeff ν at' y - (1 + Ks y)‖ ≤
      Ka * s ^ (α : ℝ) / l ^ 2 * dist y 0 ^ (α : ℝ) := fun y hy ↦ by
    have h := norm_reflectCoeff_sub_le hν hx0 hatH y hy
    rwa [hat0, reflectCoeff_one_add] at h
  have hGm : AEStronglyMeasurable (oddReflectField ν G') (volume.restrict (ball 0 R)) :=
    aestronglyMeasurable_oddReflectField hν hx0 (hG'C.aestronglyMeasurable hBm)
  have hGb : ∀ y ∈ ball (0 : E) R, ‖oddReflectField ν G' y - oddReflectField ν G' 0‖ ≤
      KG * s ^ (α : ℝ) / l * dist y 0 ^ (α : ℝ) := by
    have h0 : oddReflectField ν G' 0 = 0 := by
      rw [oddReflectField_of_nonneg G' hx0.ge]; exact sub_self _
    intro y hy
    rw [h0, sub_zero]
    exact norm_oddReflectField_le_mul hν hx0 hGtH y hy
  have hfb' : ∀ y ∈ ball (0 : E) R, |oddExt ν ft y| ≤ Mf := abs_oddExt_le hν hx0 hftb
  -- the decay in normalized coordinates
  set ρt := ρ / l with hρt
  have hρt0 : 0 < ρt := div_pos hρ hl
  have hρδ' : ρ ≤ l / s * δ := by
    rwa [hsdef, hldef, ← Real.sqrt_div' lam hΛ.le]
  have hρtR : ρt ≤ R := by
    rw [hρt, hR, div_le_div_iff₀ hl hs]
    calc ρ * s ≤ l / s * δ * s := mul_le_mul_of_nonneg_right hρδ' hs.le
      _ = δ * l := by field_simp
  have hψt := hdec 0 R (s * M₀) (Ka * s ^ (α : ℝ) / l ^ 2) (KG * s ^ (α : ℝ) / l) Mf ‖Kk‖ F
    (oddReflectField ν G') (oddExt ν ft) (reflectCoeff ν at') Ks hR0 hFm hFb hcurl hKsm hKsM
    hKs0 ham hab hGm hGb hfb' hrefl.2 ρt ⟨hρt0, hρtR⟩
  have hL := memLp_restrict_ball_of_bound hFm hFb
  have hψR : ∫ y in ball (0 : E) R, ‖F y - ⨍ z in ball (0 : E) R, F z‖ ^ 2 ≤
      (s * M₀) ^ 2 * ((δ / s) ^ d * unitBallVolume E) := by
    rw [← hR, ← measureReal_ball_eq (x := (0 : E)) hR0]
    have hi2 : Integrable (fun y ↦ ‖F y‖ ^ 2) (volume.restrict (ball (0 : E) R)) :=
      (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
    refine (setIntegral_norm_sub_setAverage_sq_le measure_ball_lt_top.ne
      (hL.integrable one_le_two) hi2 0).trans ?_
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
      measure_ball_lt_top fun z hz ↦ ?_)
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hFb z hz) 2
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ x₀ hx₀B)
  have raw := gradCampanato_raw_bound_le (d := d) (α := (α : ℝ)) (Ka := (Ka : ℝ))
    (KG := (KG : ℝ)) (Mf := Mf) (M₀ := M₀) hs hl hδ hρt0 hCd
    (unitBallVolume_pos (E := E)).le
  set X := M₀ ^ 2 * δ ^ (-(2 * (α : ℝ))) + (Ka : ℝ) ^ 2 * M₀ ^ 2 +
    (KG : ℝ) ^ 2 + Mf ^ 2 * δ ^ (2 - 2 * (α : ℝ)) with hX
  have hψt2 : ∫ z in ball 0 ρt, ‖F z - ⨍ z' in ball 0 ρt, F z'‖ ^ 2 ≤
      Cd * ρt ^ b * Q * X := by
    refine hψt.trans (le_trans ?_ raw)
    rw [hR]
    have hρR : 0 ≤ ρt / (δ / s) := by positivity
    gcongr
  -- back to the original coordinates
  have hFeq : ∀ z ∈ ball (0 : E) ρt ∩ halfSpace ν,
      F z = adjM (gradientWithin w (halfBall ν x₀ δ) (x₀ + M z)) - 0 := by
    intro z hz
    have hzB : z ∈ Bt := ⟨ball_subset_closedBall (ball_subset_ball hρtR hz.1), hz.2⟩
    rw [sub_zero, hF, oddReflectField_of_nonneg _ hz.2, hgT z hzB]
  have hρtδ : s * ρt ≤ δ := by
    calc s * ρt ≤ s * R := mul_le_mul_of_nonneg_left hρtR hs.le
      _ = δ := by rw [hR]; field_simp
  have htr := flat_decay_transfer hν hx₀ hδ hw.1 hm hMν hs hl hMn hMn' hρtδ 0
    (hL.mono_measure (Measure.restrict_mono (ball_subset_ball hρtR) le_rfl)) hFeq hS
  have hl2 : l ^ 2 = lam := Real.sq_sqrt hlam.le
  have hρtb : ρt ^ b = ρ ^ b * l ^ (-b) := by
    rw [hρt, Real.div_rpow hρ.le hl.le, Real.rpow_neg hl.le, div_eq_mul_inv]
  calc _ ≤ s ^ d * ((1 / l) ^ 2 * ∫ z in ball 0 ρt, ‖F z - ⨍ z' in ball 0 ρt, F z'‖ ^ 2) :=
        htr
    _ ≤ s ^ d * ((1 / l) ^ 2 * (Cd * ρt ^ b * Q * X)) := by
        gcongr
    _ = _ := by
        rw [hρtb, div_pow, one_pow, hl2, hX]
        ring

/-! ### The Dirichlet class -/

variable (E) in
/-- The Dirichlet class with zero boundary datum:
`Sol ν a G f x r w := IsDirichletSolOn ν a G f 0 x r w` (no symmetry of `a`). -/
@[expose] def dirichletClass : HalfBallSolClass E where
  Sol ν a G f x r w := IsDirichletSolOn ν a G f 0 x r w
  contDiffOn h := h.1
  restrict hν h hs hy hsub hsub' := h.restrict hν hs hy hsub hsub'
  isWeakSolOn h := h.isWeakSolOn

/-- **Flat Campanato decay for the Dirichlet class** (GM). The Dirichlet bound
`campanato_decay_at_flat_point_dirichlet` does not involve `‖G(x₀)‖`, so it implies the
`Div.FlatDecay` shape for every `M_G ≥ 0`. -/
theorem exists_flatDecay_dirichletClass {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Λ : ℝ}
    (hlam : 0 < lam) : ∃ CF : ℝ, 0 ≤ CF ∧ FlatDecay (dirichletClass E) α lam Λ CF := by
  obtain ⟨CF, hCF, hflat⟩ := campanato_decay_at_flat_point_dirichlet E hα hα1 (Λ := Λ) hlam
  refine ⟨CF, hCF, fun ν x₀ Ka KG Mf M₀ MG δ a G f w hν hx₀ hδ hell ha hG hMG hfm hfb hw hM₀
    S hS ρ hρ hρδ ↦ ?_⟩
  refine (hflat ν x₀ Ka KG Mf M₀ δ a G f w hν hx₀ hδ hell ha hG hfm hfb hw hM₀ S hS ρ hρ
    hρδ).trans ?_
  have hx₀B : x₀ ∈ halfBall ν x₀ δ := ⟨mem_closedBall_self hδ.le, mem_halfSpace.2 hx₀.ge⟩
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ x₀ hx₀B)
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans hMG
  have hM : M₀ ^ 2 ≤ (M₀ + MG) ^ 2 := pow_le_pow_left₀ hM₀0 (by linarith) 2
  have hρb : 0 ≤ ρ ^ ((finrank ℝ E : ℝ) + 2 * α) := Real.rpow_nonneg hρ.le _
  have hδ1 : 0 ≤ δ ^ (-(2 * (α : ℝ))) := Real.rpow_nonneg hδ.le _
  gcongr

end BasicElliptic.Div
