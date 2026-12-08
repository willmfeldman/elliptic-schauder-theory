/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Statements.DivDirichlet
public import BasicElliptic.Div.Boundary.StrongToWeak

/-!
# Strong Dirichlet solutions are weak Dirichlet solutions

`Div.isDirichletSolOn_of_strong` proves `Div.DirichletStrongToWeakStatement`: if
`w ∈ C¹(B_r⁺) ∩ C²(Ω)`, `Ω = ball x r ∩ {⟪·, ν⟫ > 0}`, `a, G` are continuous on `B_r⁺` and `C¹` in
`Ω`, `f ∈ L¹(B_r⁺)`, `-div (a ∇w - G) = f` in `Ω` and `w = g` on the flat part, then `w` is a
Dirichlet weak solution on `halfBall ν x r` (`Div.IsDirichletSolOn ν a G f g x r w`).

## Proof

Apply the generalized core identity `Div.setIntegral_halfBall_inner_gradient_eq` to
`Vb = a ∇w - G` (with `∇w = gradientWithin w B_r⁺`, continuous on `B_r⁺`), `V = a ∇w - G` in `Ω`,
and `-div V = f`. Its flat hypothesis `φ ⟪Vb, ν⟫ = 0` on `ball x r ∩ flatPart ν` holds because the
tests vanish on the flat part; no boundary condition on the flux is needed. If the ball misses
`Ω`, the half ball is a null set and the identity is trivial.

## References

* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001, §8.1.
-/

public section

open MeasureTheory Metric Set RealInnerProductSpace
open scoped Gradient

namespace BasicElliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- **Strong ⇒ weak**, linear Dirichlet problem (`Div.DirichletStrongToWeakStatement`). -/
theorem Div.isDirichletSolOn_of_strong : Div.DirichletStrongToWeakStatement E := by
  intro ν x r a G f g w hν hr hw hw2 ha ha1 hG hG1 hf hdiv hbd
  refine ⟨hw, hbd, fun φ hφ hφ0 ↦ ?_⟩
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν
  rcases le_or_gt ⟪x, ν⟫ (-r) with hx | hx
  · have h0 : volume (halfBall ν x r) = 0 :=
      measure_mono_null (halfBall_subset_flatPart hν hx) (volume_flatPart hν0)
    simp [Measure.restrict_eq_zero.2 h0]
  set B := halfBall ν x r with hB
  set gW := gradientWithin w B with hgW
  have hΩo : IsOpen (ball x r ∩ openHalfSpace ν) := isOpen_ball.inter (isOpen_openHalfSpace ν)
  have hgc : ContinuousOn gW B := continuousOn_gradientWithin_halfBall hν hr hx hw
  have hgrad := contDiffOn_gradient_of_contDiffOn_two hΩo hw2
  have key := Div.setIntegral_halfBall_inner_gradient_eq hν
    (V := fun z ↦ a z (∇ w z) - G z)
    (Vb := fun y ↦ a y (gW y) - G y) (g := f) ((ha1.clm_apply hgrad).sub hG1)
    ((ha.clm_apply hgc).sub hG) (fun y hy ↦ by
      rw [hgW, hB, gradientWithin_halfBall_eq hy])
    hf hdiv hφ fun y hy ↦ by rw [hφ0 y hy.2, zero_mul]
  have hφc := continuous_gradient_of_isTestFn hφ
  have hi1 : IntegrableOn (fun y ↦ ⟪a y (gW y), ∇ φ y⟫) B :=
    ContinuousOn.integrableOn_compact (isCompact_halfBall ν x r)
      ((ha.clm_apply hgc).inner hφc.continuousOn)
  have hi2 : IntegrableOn (fun y ↦ ⟪G y, ∇ φ y⟫) B :=
    ContinuousOn.integrableOn_compact (isCompact_halfBall ν x r) (hG.inner hφc.continuousOn)
  simp only [inner_sub_left] at key
  rw [integral_sub hi1 hi2] at key
  linarith

end BasicElliptic
