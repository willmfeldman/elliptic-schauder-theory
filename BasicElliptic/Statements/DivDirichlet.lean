/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Div
public import BasicElliptic.Defs.Elliptic
public import BasicElliptic.Defs.Holder
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Headline statements: divergence form, Dirichlet condition on a flat boundary

One `def …Statement : Prop` per headline result, in the conventions of
`BasicElliptic/Statements/Div.lean`. Unlike the conormal statements, the coefficient `a` need not
be symmetric: the odd reflection of a Dirichlet problem is again a divergence-form problem for
any `a`.

## References

* [GM] M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, Pisa, 2012.
* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set RealInnerProductSpace
open scoped NNReal Gradient

namespace BasicElliptic

namespace Div

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dirichlet flat-boundary `C^{1,α}` regularity, divergence form** (GM; GT Thm 8.33 in the
`C¹`-weak setting). A Dirichlet weak solution `w ∈ C¹(B_r⁺)` of `-div (a ∇w - G) = f` with
`w = g` on the flat part, `a` uniformly elliptic (not necessarily symmetric) and `C^α`, `G ∈ C^α`,
`f` bounded and measurable, and `g ∈ C^{1,α}(B_r⁺)`, is `C^{1,α}` on `B_{r/2}⁺`. -/
def C1HolderHalfBallDirichletStatement : Prop :=
  ∀ (α : ℝ≥0), 0 < α → α < 1 →
  ∀ (ν x : E) (r lam Λ : ℝ) (Ka KG : ℝ≥0) (Mf : ℝ) (a : E → E →L[ℝ] E) (G : E → E)
    (f g w : E → ℝ),
    ‖ν‖ = 1 → 0 < r → -r < ⟪x, ν⟫ → 0 < lam →
    IsUniformlyElliptic lam Λ a (halfBall ν x r) →
    HolderOnWith Ka α a (halfBall ν x r) → HolderOnWith KG α G (halfBall ν x r) →
    AEStronglyMeasurable f (volume.restrict (halfBall ν x r)) →
    (∀ y ∈ halfBall ν x r, |f y| ≤ Mf) →
    ContDiffHolderOn 1 α g (halfBall ν x r) →
    IsDirichletSolOn ν a G f g x r w →
    ContDiffHolderOn 1 α w (halfBall ν x (r / 2))

/-- **Scaled Dirichlet flat-boundary `C^{1,α}` estimate, divergence form** (GM, scaled):
`r |∇w(x)| + r^{1+α} [∇w]_{α, B_{r/2}⁺}
  ≤ C (osc_{B_r⁺} w + r^{1+α} [G]_α + r^{1+α} [∇g]_α + r ‖∇g‖_∞ + r² ‖f‖_∞)`,
with `C = C(E, α, lam, Λ, K)` whenever `[a]_{α, B_r⁺} r^α ≤ K`. -/
def C1HolderHalfBallDirichletEstimateStatement : Prop :=
  ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (lam Λ K : ℝ), 0 < lam →
  ∃ C : ℝ, ∀ (ν x : E) (r : ℝ) (Ka KG Kg : ℝ≥0) (Mg Mf : ℝ) (a : E → E →L[ℝ] E)
    (G : E → E) (f g w : E → ℝ),
    ‖ν‖ = 1 → 0 < r → -r < ⟪x, ν⟫ →
    IsUniformlyElliptic lam Λ a (halfBall ν x r) →
    HolderOnWith Ka α a (halfBall ν x r) → (Ka : ℝ) * r ^ (α : ℝ) ≤ K →
    HolderOnWith KG α G (halfBall ν x r) →
    AEStronglyMeasurable f (volume.restrict (halfBall ν x r)) →
    (∀ y ∈ halfBall ν x r, |f y| ≤ Mf) →
    ContDiffOn ℝ 1 g (halfBall ν x r) →
    HolderOnWith Kg α (fderivWithin ℝ g (halfBall ν x r)) (halfBall ν x r) →
    (∀ y ∈ halfBall ν x r, ‖fderivWithin ℝ g (halfBall ν x r) y‖ ≤ Mg) →
    IsDirichletSolOn ν a G f g x r w →
    r * ‖fderivWithin ℝ w (halfBall ν x r) x‖ +
        r ^ (1 + (α : ℝ)) *
          holderSeminormOn α (fderivWithin ℝ w (halfBall ν x r)) (halfBall ν x (r / 2)) ≤
      C * (regionOsc w (halfBall ν x r) + r ^ (1 + (α : ℝ)) * KG +
        r ^ (1 + (α : ℝ)) * Kg + r * Mg + r ^ 2 * Mf)

/-- **Strong ⇒ weak, linear Dirichlet problem**. Let `B_r^+ = ball x r ∩ {⟪·, ν⟫ > 0}` (open).
If `w ∈ C¹(halfBall ν x r) ∩ C²(B_r^+)`, `a, G` are continuous on the closed half ball and `C¹`
on `B_r^+`, `f` is integrable on the half ball, `-div (a ∇w - G) = f` pointwise in `B_r^+` and
`w = g` on the flat part, then `w` is a Dirichlet weak solution. -/
def DirichletStrongToWeakStatement : Prop :=
  ∀ (ν x : E) (r : ℝ) (a : E → E →L[ℝ] E) (G : E → E) (f g w : E → ℝ),
    ‖ν‖ = 1 → 0 < r →
    ContDiffOn ℝ 1 w (halfBall ν x r) → ContDiffOn ℝ 2 w (ball x r ∩ openHalfSpace ν) →
    ContinuousOn a (halfBall ν x r) → ContDiffOn ℝ 1 a (ball x r ∩ openHalfSpace ν) →
    ContinuousOn G (halfBall ν x r) → ContDiffOn ℝ 1 G (ball x r ∩ openHalfSpace ν) →
    IntegrableOn f (halfBall ν x r) →
    (∀ y ∈ ball x r ∩ openHalfSpace ν, -divergence (fun z ↦ a z (∇ w z) - G z) y = f y) →
    (∀ y ∈ halfBall ν x r ∩ flatPart ν, w y = g y) →
    IsDirichletSolOn ν a G f g x r w

end Div

end BasicElliptic
