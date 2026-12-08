/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Boundary.HalfBall
public import BasicElliptic.Defs.Elliptic
public import Mathlib.MeasureTheory.Integral.Average
import BasicElliptic.Normalize.ChangeOfVariables

/-!
# Classes of flat-boundary solutions

The near-boundary Campanato patching (`Div/Boundary/Patch.lean`), the local Hölder bound
(`LocalHolder.lean`), the hole-filling estimate (`Estimate.lean`) and the headline theorems
(`Main.lean`) use a boundary solution only through four facts: it is `C¹` on the closed half
ball, it restricts to smaller half balls, it is an interior weak solution away from the flat
part, and it satisfies a Campanato decay at points of the flat part. This file packages them.

* `Div.HalfBallSolClass E`: a predicate `Sol ν a G f x r w` ("`w` solves the boundary problem on
  `halfBall ν x r` with data `a, G, f`") with the first three facts as fields.
* `Div.FlatDecay C α lam Λ CF`: the Campanato decay at flat points with constant `CF`
  (the conclusion of `Div.campanato_decay_at_flat_point` with `C.Sol` for the hypotheses
  `IsSymmetricOn a _ ∧ IsConormalSolOn ν a G f x₀ δ w`).
* `Div.conormalClass E`: the conormal problem with symmetric coefficients,
  `Sol ν a G f x r w := IsSymmetricOn a (halfBall ν x r) ∧ IsConormalSolOn ν a G f x r w`.

Restriction and the interior equation for conormal solutions
(`Div.IsConormalSolOn.restrict_halfBall`, `Div.IsConormalSolOn.isWeakSolOn`) also live here.

## Proof

Restriction is `IsWeakSolWithin.restrict` (tests supported in `ball y s` only see
`halfBall ν y s`); in the open part `ball x r ∩ openHalfSpace ν` the within-gradient is the
gradient.
-/

open MeasureTheory Metric Set Filter RealInnerProductSpace InnerProductSpace Module
open scoped Gradient NNReal

@[expose] public section

namespace BasicElliptic.Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Restriction of a conormal solution to a smaller half ball. -/
theorem IsConormalSolOn.restrict_halfBall {ν x y : E} {r s : ℝ} {a : E → E →L[ℝ] E}
    {G : E → E} {f : E → ℝ} {w : E → ℝ} (hν : ‖ν‖ = 1) (h : IsConormalSolOn ν a G f x r w)
    (hs : 0 < s) (hy : -s < ⟪y, ν⟫) (hsub : closedBall y s ⊆ closedBall x r)
    (hsub' : ball y s ⊆ ball x r) : IsConormalSolOn ν a G f y s w :=
  IsWeakSolWithin.restrict h hsub' (inter_subset_inter_left _ hsub)
    (fun _ hz ↦ ⟨ball_subset_closedBall hz.2, hz.1.2⟩) (measurableSet_halfBall ν x r)
    (measurableSet_halfBall ν y s) (uniqueDiffOn_halfBall hν hs hy)

/-- A conormal solution is an interior weak solution on `ball x r ∩ openHalfSpace ν`. -/
theorem IsConormalSolOn.isWeakSolOn {ν x : E} {r : ℝ} {a : E → E →L[ℝ] E}
    {G : E → E} {f : E → ℝ} {w : E → ℝ} (h : IsConormalSolOn ν a G f x r w) :
    IsWeakSolOn a G f (ball x r ∩ openHalfSpace ν) w := by
  set U := ball x r ∩ openHalfSpace ν with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_openHalfSpace ν)
  have hUB : U ⊆ halfBall ν x r := fun z hz ↦
    ⟨ball_subset_closedBall hz.1, mem_halfSpace.2 (mem_openHalfSpace.1 hz.2).le⟩
  have h' := IsWeakSolWithin.restrict h inter_subset_left hUB
    (fun _ hz ↦ hz.2) (measurableSet_halfBall ν x r) hUo.measurableSet hUo.uniqueDiffOn
  refine ⟨h'.1, fun φ hφ ↦ ?_⟩
  have key := h'.2 φ hφ
  have hg : ∀ y ∈ U, gradientWithin w U y = ∇ w y := fun y hy ↦ by
    rw [gradientWithin, gradient, fderivWithin_of_isOpen hUo hy]
  rw [setIntegral_congr_fun hUo.measurableSet (g := fun y ↦ ⟪a y (∇ w y), ∇ φ y⟫)
    fun y hy ↦ by simp only [hg y hy]] at key
  exact key

variable (E) in
/-- A class of solutions of a divergence-form problem on half balls `halfBall ν x r`:
`Sol ν a G f x r w` says that `w` solves the problem with coefficients `a`, field `G` and
right-hand side `f` on `halfBall ν x r` (the boundary condition on the flat part is up to the
class). The fields are the properties the flat-boundary `C^{1,α}` theory uses besides the
flat Campanato decay (`Div.FlatDecay`). -/
structure HalfBallSolClass where
  /-- The solution predicate `Sol ν a G f x r w`. -/
  Sol : E → (E → E →L[ℝ] E) → (E → E) → (E → ℝ) → E → ℝ → (E → ℝ) → Prop
  /-- Solutions are `C¹` on the closed half ball. -/
  contDiffOn {ν : E} {a : E → E →L[ℝ] E} {G : E → E} {f : E → ℝ} {x : E} {r : ℝ}
    {w : E → ℝ} : Sol ν a G f x r w → ContDiffOn ℝ 1 w (halfBall ν x r)
  /-- Solutions restrict to smaller half balls. -/
  restrict {ν : E} {a : E → E →L[ℝ] E} {G : E → E} {f : E → ℝ} {x y : E} {r s : ℝ}
    {w : E → ℝ} : ‖ν‖ = 1 → Sol ν a G f x r w → 0 < s → -s < ⟪y, ν⟫ →
      closedBall y s ⊆ closedBall x r → ball y s ⊆ ball x r → Sol ν a G f y s w
  /-- Solutions are interior weak solutions away from the flat part. -/
  isWeakSolOn {ν : E} {a : E → E →L[ℝ] E} {G : E → E} {f : E → ℝ} {x : E} {r : ℝ}
    {w : E → ℝ} : Sol ν a G f x r w → IsWeakSolOn a G f (ball x r ∩ openHalfSpace ν) w

/-- **Campanato decay at flat points** for a class `C`, with constant `CF`: for a solution on
`halfBall ν x₀ δ` with `⟪x₀, ν⟫ = 0`, `‖∇w‖ ≤ M₀`, `‖G(x₀)‖ ≤ M_G`, every `S ⊆ halfSpace ν`
and `0 < ρ ≤ √(lam/Λ) δ`,

`∫_{B_ρ(x₀) ∩ S} ‖∇w - (∇w)_{B_ρ(x₀) ∩ S}‖²`
  `≤ CF ρ^{d+2α} ((M₀ + M_G)² δ^{-2α} + K_a² (M₀ + M_G)² + K_G² + M_f² δ^{2-2α})`.

For the conormal class this is `Div.campanato_decay_at_flat_point`. A class whose decay does not
involve `M_G` satisfies it for every `M_G ≥ 0`. -/
def FlatDecay (C : HalfBallSolClass E) (α : ℝ≥0) (lam Λ CF : ℝ) : Prop :=
  ∀ (ν x₀ : E) (Ka KG : ℝ≥0) (Mf M₀ MG δ : ℝ) (a : E → E →L[ℝ] E)
      (G : E → E) (f : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → ⟪x₀, ν⟫ = 0 → 0 < δ →
      IsUniformlyElliptic lam Λ a (halfBall ν x₀ δ) →
      HolderOnWith Ka α a (halfBall ν x₀ δ) → HolderOnWith KG α G (halfBall ν x₀ δ) →
      ‖G x₀‖ ≤ MG →
      AEStronglyMeasurable f (volume.restrict (halfBall ν x₀ δ)) →
      (∀ y ∈ halfBall ν x₀ δ, |f y| ≤ Mf) → C.Sol ν a G f x₀ δ w →
      (∀ y ∈ halfBall ν x₀ δ, ‖gradientWithin w (halfBall ν x₀ δ) y‖ ≤ M₀) →
      ∀ (S : Set E), S ⊆ halfSpace ν → ∀ ρ : ℝ, 0 < ρ → ρ ≤ √(lam / Λ) * δ →
        ∫ y in ball x₀ ρ ∩ S, ‖gradientWithin w (halfBall ν x₀ δ) y -
            ⨍ z in ball x₀ ρ ∩ S, gradientWithin w (halfBall ν x₀ δ) z‖ ^ 2 ≤
          CF * ρ ^ ((finrank ℝ E : ℝ) + 2 * α) *
            ((M₀ + MG) ^ 2 * δ ^ (-(2 * (α : ℝ))) + (Ka : ℝ) ^ 2 * (M₀ + MG) ^ 2 +
              (KG : ℝ) ^ 2 + Mf ^ 2 * δ ^ (2 - 2 * (α : ℝ)))

variable (E) in
/-- The conormal class: symmetric coefficients and a conormal weak solution
(`IsConormalSolOn`) on the half ball. -/
def conormalClass : HalfBallSolClass E where
  Sol ν a G f x r w := IsSymmetricOn a (halfBall ν x r) ∧ IsConormalSolOn ν a G f x r w
  contDiffOn h := h.2.1
  restrict hν h hs hy hsub hsub' :=
    ⟨fun z hz ↦ h.1 z (inter_subset_inter_left _ hsub hz),
      h.2.restrict_halfBall hν hs hy hsub hsub'⟩
  isWeakSolOn h := h.2.isWeakSolOn

end BasicElliptic.Div
