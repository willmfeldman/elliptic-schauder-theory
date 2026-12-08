/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Div
public import BasicElliptic.Normalize.ChangeOfVariables
public import BasicElliptic.Div.Boundary.StrongToWeak

/-!
# Dirichlet weak solutions on half balls: basic operations

For the Dirichlet notion `Div.IsDirichletSolOn ν a G f g x r w` on `B_r⁺ = halfBall ν x r`
(tests in `C¹_c(ball x r)` vanishing on `flatPart ν`):

* `BasicElliptic.Div.IsDirichletSolOn.restrict`: restriction to a smaller half ball
  `halfBall ν y s` with `closedBall y s ⊆ closedBall x r`, `ball y s ⊆ ball x r`.
* `BasicElliptic.Div.IsDirichletSolOn.isWeakSolOn`: `w` is an interior weak solution on
  `ball x r ∩ openHalfSpace ν`.
* `BasicElliptic.Div.IsDirichletSolOn.sub`: data reduction. For `g ∈ C¹(B_r⁺)`, `w - g` solves the
  problem with `G - a ∇g` and Dirichlet datum `0` (same `f`).
* `BasicElliptic.Div.setIntegral_halfBall_inner_const_eq_zero_of_dirichlet`:
  `∫_{B_r⁺} ⟪c, ∇φ⟫ = 0` for constant `c` and tests vanishing on the flat part;
  hence `BasicElliptic.Div.IsDirichletSolOn.sub_const`: subtracting a constant field from `G`
  keeps the identity.
* `BasicElliptic.Div.IsDirichletSolOn.comp_affine`: transport under `T z = x₀ + M z` with
  `x₀ ∈ flatPart ν` and `⟪M z, ν⟫ = m ⟪z, ν⟫`, `m > 0`, to the inscribed half ball
  `halfBall ν 0 ρ`, `‖M‖ ρ ≤ r`, with `ã = M⁻¹ (a ∘ T) M⁻†`, `G̃ = M⁻¹ (G ∘ T)`, `f̃ = f ∘ T`,
  `g̃ = g ∘ T`.

## Proof

Restriction and transport are the test-predicate versions
`Div.IsWeakEqOnWith.restrict_gradientWithin` and `Div.IsWeakEqOnWith.comp_affine_gradientWithin`
with the predicate "vanishes on `flatPart ν`", which `T` preserves since
`T⁻¹ (flatPart ν) = flatPart ν`. Tests in `C¹_c(ball x r ∩ openHalfSpace ν)` vanish on the flat
part, which gives the interior solution. The constant-field identity is the
generalized strong-to-weak core identity `Div.setIntegral_halfBall_inner_gradient_eq` with `V = c`
(no divergence; `φ ⟪c, ν⟫ = 0` on the flat part because `φ` vanishes there).

## References

* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001, §8.1.
-/

public section

open MeasureTheory Metric Set RealInnerProductSpace ContinuousLinearMap
open scoped Gradient

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The weak identity of a Dirichlet solution, as an identity with the test predicate
"vanishes on `Γ`". -/
theorem IsDirichletSolWithin.isWeakEqOnWith {a : E → E →L[ℝ] E} {G : E → E} {f g : E → ℝ}
    {s Γ U : Set E} {w : E → ℝ} (h : IsDirichletSolWithin a G f g s Γ U w) :
    IsWeakEqOnWith (fun φ ↦ ∀ y ∈ Γ, φ y = 0) a G f (gradientWithin w s) s U :=
  h.2.2

/-- Restriction of a Dirichlet solution to a smaller half ball. -/
theorem IsDirichletSolOn.restrict {ν x y : E} {r s : ℝ} {a : E → E →L[ℝ] E} {G : E → E}
    {f g : E → ℝ} {w : E → ℝ} (hν : ‖ν‖ = 1) (h : IsDirichletSolOn ν a G f g x r w)
    (hs : 0 < s) (hy : -s < ⟪y, ν⟫) (hsub : closedBall y s ⊆ closedBall x r)
    (hsub' : ball y s ⊆ ball x r) : IsDirichletSolOn ν a G f g y s w := by
  have hBB : halfBall ν y s ⊆ halfBall ν x r := inter_subset_inter_left _ hsub
  exact ⟨h.1.mono hBB, fun z hz ↦ h.2.1 z ⟨hBB hz.1, hz.2⟩,
    IsWeakEqOnWith.restrict_gradientWithin h.1 h.isWeakEqOnWith (fun _ _ hφ ↦ hφ) hsub' hBB
      (fun _ hz ↦ ⟨ball_subset_closedBall hz.2, hz.1.2⟩) (measurableSet_halfBall ν x r)
      (measurableSet_halfBall ν y s) (uniqueDiffOn_halfBall hν hs hy)⟩

/-- A Dirichlet solution is an interior weak solution on `ball x r ∩ openHalfSpace ν`. -/
theorem IsDirichletSolOn.isWeakSolOn {ν x : E} {r : ℝ} {a : E → E →L[ℝ] E} {G : E → E}
    {f g : E → ℝ} {w : E → ℝ} (h : IsDirichletSolOn ν a G f g x r w) :
    IsWeakSolOn a G f (ball x r ∩ openHalfSpace ν) w := by
  set U := ball x r ∩ openHalfSpace ν with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_openHalfSpace ν)
  have hUB : U ⊆ halfBall ν x r := fun z hz ↦
    ⟨ball_subset_closedBall hz.1, mem_halfSpace.2 (mem_openHalfSpace.1 hz.2).le⟩
  have h' := IsWeakEqOnWith.restrict_gradientWithin (P' := fun _ ↦ True) h.1 h.isWeakEqOnWith
    (fun φ hφ _ y hy ↦ (hφ.eq_zero_and_gradient_eq_zero fun hyU : y ∈ U ↦
      (mem_openHalfSpace.1 hyU.2).ne' hy).1)
    inter_subset_left hUB (fun _ hz ↦ hz.2) (measurableSet_halfBall ν x r) hUo.measurableSet
    hUo.uniqueDiffOn
  refine ⟨h.1.mono hUB, fun φ hφ ↦ ?_⟩
  have key := h' φ hφ trivial
  have hg : ∀ y ∈ U, gradientWithin w U y = ∇ w y := fun y hy ↦ by
    rw [gradientWithin, gradient, fderivWithin_of_isOpen hUo hy]
  rw [setIntegral_congr_fun hUo.measurableSet (g := fun y ↦ ⟪a y (∇ w y), ∇ φ y⟫)
    fun y hy ↦ by simp only [hg y hy]] at key
  exact key

/-- **Data reduction.** If `w` solves the Dirichlet problem with datum `g ∈ C¹(B_r⁺)`, then `w - g`
solves it with `G - a ∇g` (`∇g = gradientWithin g B_r⁺`), the same `f`, and datum `0`. -/
theorem IsDirichletSolOn.sub {ν x : E} {r : ℝ} {a : E → E →L[ℝ] E} {G : E → E}
    {f g : E → ℝ} {w : E → ℝ} (hν : ‖ν‖ = 1) (hr : 0 < r) (hx : -r < ⟪x, ν⟫)
    (h : IsDirichletSolOn ν a G f g x r w) (hg : ContDiffOn ℝ 1 g (halfBall ν x r))
    (ha : ContinuousOn a (halfBall ν x r)) (hG : ContinuousOn G (halfBall ν x r)) :
    IsDirichletSolOn ν a (fun y ↦ G y - a y (gradientWithin g (halfBall ν x r) y)) f 0 x r
      (w - g) := by
  set B := halfBall ν x r with hB
  have hu := uniqueDiffOn_halfBall hν hr hx
  have hBc : IsCompact B := isCompact_halfBall ν x r
  have hBm : MeasurableSet B := measurableSet_halfBall ν x r
  refine ⟨h.1.sub hg, fun y hy ↦ by simp [h.2.1 y hy], fun φ hφ hφ0 ↦ ?_⟩
  have key := h.2.2 φ hφ hφ0
  have hφc := continuous_gradient_of_isTestFn hφ
  have hwc := continuousOn_gradientWithin_halfBall hν hr hx h.1
  have hgc := continuousOn_gradientWithin_halfBall hν hr hx hg
  have hgrad : ∀ y ∈ B, gradientWithin (w - g) B y =
      gradientWithin w B y - gradientWithin g B y := fun y hy ↦ by
    rw [gradientWithin, gradientWithin, gradientWithin,
      fderivWithin_sub (hu y hy) ((h.1.differentiableOn one_ne_zero) y hy)
        ((hg.differentiableOn one_ne_zero) y hy), map_sub]
  have i1 : IntegrableOn (fun y ↦ ⟪a y (gradientWithin w B y), ∇ φ y⟫) B :=
    ContinuousOn.integrableOn_compact hBc ((ha.clm_apply hwc).inner hφc.continuousOn)
  have i2 : IntegrableOn (fun y ↦ ⟪a y (gradientWithin g B y), ∇ φ y⟫) B :=
    ContinuousOn.integrableOn_compact hBc ((ha.clm_apply hgc).inner hφc.continuousOn)
  have i3 : IntegrableOn (fun y ↦ ⟪G y, ∇ φ y⟫) B :=
    ContinuousOn.integrableOn_compact hBc (hG.inner hφc.continuousOn)
  have e1 : ∫ y in B, ⟪a y (gradientWithin (w - g) B y), ∇ φ y⟫ =
      ∫ y in B, (⟪a y (gradientWithin w B y), ∇ φ y⟫ - ⟪a y (gradientWithin g B y), ∇ φ y⟫) :=
    setIntegral_congr_fun hBm fun y hy ↦ by simp only [hgrad y hy, map_sub, inner_sub_left]
  have e2 : ∫ y in B, ⟪G y - a y (gradientWithin g B y), ∇ φ y⟫ =
      ∫ y in B, (⟪G y, ∇ φ y⟫ - ⟪a y (gradientWithin g B y), ∇ φ y⟫) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp only [inner_sub_left])
  rw [e1, e2, integral_sub i1 i2, integral_sub i3 i2, key]
  ring

/-- **Constant fields have no weak divergence against Dirichlet tests**: for `φ ∈ C¹_c(ball x r)`
vanishing on `flatPart ν`, `∫_{B_r⁺} ⟪c, ∇φ⟫ = 0`. -/
theorem setIntegral_halfBall_inner_const_eq_zero_of_dirichlet {ν x : E} {r : ℝ} (hν : ‖ν‖ = 1)
    (c : E) {φ : E → ℝ} (hφ : IsTestFn (ball x r) φ) (hφ0 : ∀ y ∈ flatPart ν, φ y = 0) :
    ∫ y in halfBall ν x r, ⟪c, ∇ φ y⟫ = 0 := by
  have key := setIntegral_halfBall_inner_gradient_eq hν (V := fun _ ↦ c) (Vb := fun _ ↦ c)
    (g := 0) contDiffOn_const continuousOn_const (fun _ _ ↦ rfl) integrableOn_zero
    (fun y _ ↦ by simp [divergence]) hφ fun y hy ↦ by rw [hφ0 y hy.2, zero_mul]
  simpa using key

/-- **Subtracting a constant field** from `G` keeps the Dirichlet identity. -/
theorem IsDirichletSolOn.sub_const {ν x : E} {r : ℝ} {a : E → E →L[ℝ] E} {G : E → E}
    {f g : E → ℝ} {w : E → ℝ} (hν : ‖ν‖ = 1) (h : IsDirichletSolOn ν a G f g x r w) (c : E) :
    IsDirichletSolOn ν a (fun y ↦ G y - c) f g x r w := by
  refine ⟨h.1, h.2.1, fun φ hφ hφ0 ↦ ?_⟩
  have h0 := setIntegral_halfBall_inner_const_eq_zero_of_dirichlet hν c hφ hφ0
  have hBm : MeasurableSet (halfBall ν x r) := measurableSet_halfBall ν x r
  have hci : IntegrableOn (fun y ↦ ⟪c, ∇ φ y⟫) (halfBall ν x r) :=
    ContinuousOn.integrableOn_compact (isCompact_halfBall ν x r)
      (continuousOn_const.inner (continuous_gradient_of_isTestFn hφ).continuousOn)
  have hsplit : ∫ y in halfBall ν x r, ⟪G y - c, ∇ φ y⟫ = ∫ y in halfBall ν x r, ⟪G y, ∇ φ y⟫ := by
    simp only [inner_sub_left]
    by_cases hGi : IntegrableOn (fun y ↦ ⟪G y, ∇ φ y⟫) (halfBall ν x r)
    · rw [integral_sub hGi hci, h0, sub_zero]
    · have hGi' : ¬ IntegrableOn (fun y ↦ ⟪G y, ∇ φ y⟫ - ⟪c, ∇ φ y⟫) (halfBall ν x r) :=
        fun hi ↦ hGi ((hi.add hci).congr_fun (fun y _ ↦ sub_add_cancel _ _) hBm)
      rw [integral_undef hGi, integral_undef hGi']
  rw [hsplit]
  exact h.2.2 φ hφ hφ0

/-- **Transport of a Dirichlet solution.** Let `M` preserve the half space,
`⟪M z, ν⟫ = m ⟪z, ν⟫` with `m > 0`, and let `x₀ ∈ flatPart ν`. If `w` is a Dirichlet solution on
`halfBall ν x₀ r` with datum `g`, then `w̃ = w(x₀ + M ·)` is a Dirichlet solution on the inscribed
half ball `halfBall ν 0 ρ` whenever `‖M‖ ρ ≤ r`, with `ã = M⁻¹ (a ∘ T) M⁻†`, `G̃ = M⁻¹ (G ∘ T)`,
`f̃ = f ∘ T` and datum `g̃ = g ∘ T`. -/
theorem IsDirichletSolOn.comp_affine {ν : E} (hν : ‖ν‖ = 1) {a : E → E →L[ℝ] E} {G : E → E}
    {f g : E → ℝ} {x₀ : E} {r : ℝ} {w : E → ℝ} (h : IsDirichletSolOn ν a G f g x₀ r w)
    (hx₀ : ⟪x₀, ν⟫ = 0) (hr : 0 < r) {M : E ≃L[ℝ] E} {m : ℝ} (hm : 0 < m)
    (hMν : ∀ z, ⟪M z, ν⟫ = m * ⟪z, ν⟫) {ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ‖(M : E →L[ℝ] E)‖ * ρ ≤ r) :
    IsDirichletSolOn ν
      (fun z ↦ (M.symm : E →L[ℝ] E) ∘L a (x₀ + M z) ∘L adjoint (M.symm : E →L[ℝ] E))
      (fun z ↦ M.symm (G (x₀ + M z))) (fun z ↦ f (x₀ + M z)) (fun z ↦ g (x₀ + M z)) 0 ρ
      (fun z ↦ w (x₀ + M z)) := by
  set T : E → E := fun z ↦ x₀ + M z with hT
  have hHB := halfBall_subset_preimage_affine_halfBall hm hx₀ hMν hρr
  have hw' : ContDiffOn ℝ 1 (fun z ↦ w (x₀ + M z)) (T ⁻¹' halfBall ν x₀ r) :=
    h.1.comp (contDiff_const.add M.contDiff).contDiffOn (mapsTo_preimage _ _)
  -- the flat part is invariant under `T`
  have hflat : ∀ φ : E → ℝ, (∀ z ∈ flatPart ν, φ (x₀ + M z) = 0) → ∀ y ∈ flatPart ν, φ y = 0 := by
    intro φ hφ y hy
    have hz : M.symm (y - x₀) ∈ flatPart ν := by
      have h1 := hMν (M.symm (y - x₀))
      rw [ContinuousLinearEquiv.apply_symm_apply, inner_sub_left, hx₀, hy, sub_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hm.ne'
    have := hφ _ hz
    rwa [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel] at this
  have hpre := IsWeakEqOnWith.comp_affine_gradientWithin (Q := fun ψ ↦ ∀ z ∈ flatPart ν, ψ z = 0)
    h.1 h.isWeakEqOnWith (uniqueDiffOn_halfBall hν hr (by rw [hx₀]; linarith))
    (measurableSet_halfBall ν x₀ r) M x₀ hflat
  refine ⟨hw'.mono hHB, fun z hz ↦ h.2.1 _ ⟨hHB hz.1, ?_⟩, ?_⟩
  · change ⟪x₀ + M z, ν⟫ = 0
    rw [inner_affine_eq hx₀ hMν, hz.2, mul_zero]
  · exact IsWeakEqOnWith.restrict_gradientWithin hw' hpre (fun _ _ hφ ↦ hφ)
      (ball_subset_preimage_affine_ball hr hρr) hHB
      (preimage_affine_halfBall_inter_ball_subset hm hx₀ hMν r ρ)
      (measurableSet_preimage_affine (measurableSet_halfBall ν x₀ r) M x₀)
      (measurableSet_halfBall ν 0 ρ) (uniqueDiffOn_halfBall hν hρ (by simp; linarith))

end BasicElliptic.Div
