/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Div
public import BasicElliptic.Defs.Elliptic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Headline statement: Moser's Harnack inequality

`BasicElliptic.Div.HarnackStatement E`: a nonnegative Lipschitz weak solution of
`-div (a ∇w + w b) = ⟪c, ∇w⟫` on `B_{4R}(z)`, with `a` measurable, bounded and uniformly
elliptic (not necessarily symmetric) and `b`, `c` measurable with `|b|, |c| ≤ ν / R`, satisfies
`w x ≤ C w x'` for `x, x' ∈ B_R(z)`, where `C` depends only on `finrank ℝ E`, `λ`, `Λ` and `ν`.

In the weak form `∫⟪a F, ∇φ⟫ = ∫⟪G, ∇φ⟫ + ∫ f φ` of `Div.IsWeakEqOn`, the equation is
`G = -w b` and `f = ⟪c, F⟫`, where `F` is the gradient of `w` almost everywhere: this is
GT (8.3) with `d = 0`, under the scale-invariant structure condition GT (8.85).

`BasicElliptic.Div.ConormalHarnackStatement E`: the same for a nonnegative conormal solution of
`-div (a ∇w) = 0` on a half ball, from `halfBall ν z (8R)` to `halfBall ν z R`.

The Lipschitz and boundedness hypotheses on `w` and `F` are qualitative: the constant `C` does
not depend on them.

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math.
  14 (1961), 577–591.
* E. Bombieri, E. Giusti, *Harnack's inequality for elliptic differential equations on minimal
  surfaces*, Invent. Math. 15 (1972), 24–46.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Thm 8.20.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set RealInnerProductSpace

namespace BasicElliptic

namespace Div

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Moser's Harnack inequality** (Moser 1961; GT Thm 8.20 with the structure condition (8.85)
and `d = 0`). A nonnegative Lipschitz weak solution of `-div (a ∇w + w b) = ⟪c, ∇w⟫` on
`B_{4R}(z)` satisfies `w x ≤ C w x'` for `x, x' ∈ B_R(z)`, with `C` depending only on
`finrank ℝ E`, `lam`, `Λ` and `ν`. Proved by `Div.harnack_ball` (`Div/Harnack/Main.lean`). -/
def HarnackStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∀ {lam Λ ν : ℝ}, 0 < lam → lam ≤ Λ → 0 ≤ ν →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (z : E) (R : ℝ) (a : E → E →L[ℝ] E) (b c F : E → E) (w : E → ℝ),
      0 < R →
      AEStronglyMeasurable a (volume.restrict (ball z (4 * R))) →
      IsUniformlyElliptic lam Λ a (ball z (4 * R)) →
      AEStronglyMeasurable b (volume.restrict (ball z (4 * R))) →
      AEStronglyMeasurable c (volume.restrict (ball z (4 * R))) →
      (∀ y ∈ ball z (4 * R), ‖b y‖ ≤ ν / R ∧ ‖c y‖ ≤ ν / R) →
      (∃ K, LipschitzOnWith K w (ball z (4 * R))) →
      (∀ y ∈ ball z (4 * R), 0 ≤ w y) →
      AEStronglyMeasurable F (volume.restrict (ball z (4 * R))) →
      (∃ MF : ℝ, ∀ y ∈ ball z (4 * R), ‖F y‖ ≤ MF) →
      IsWeakSolOnField a (fun y ↦ -(w y • b y)) (fun y ↦ ⟪c y, F y⟫) (ball z (4 * R)) w F →
      ∀ x ∈ ball z R, ∀ x' ∈ ball z R, w x ≤ C * w x'

/-- **Harnack's inequality for the conormal problem on a half ball.** A nonnegative conormal
weak solution `w ∈ C¹(B_{8R}⁺)` of `-div (a ∇w) = 0` on the closed half ball `halfBall ν z (8R)`
(centre on the flat part, tests not vanishing on it), with `a` measurable, bounded and uniformly
elliptic (not necessarily symmetric), satisfies `w x ≤ C w x'` for `x, x' ∈ halfBall ν z R`, with
`C` depending only on `finrank ℝ E`, `lam` and `Λ`. The radius `8R` makes room for the closed half
ball `halfBall ν z R ⊆ ball z (2R)`. Proved by `Div.conormal_harnack_halfBall`
(`Div/Harnack/Conormal.lean`) from `Div.HarnackStatement` and the even reflection. -/
def ConormalHarnackStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∀ {lam Λ : ℝ}, 0 < lam → lam ≤ Λ →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (ν z : E) (R : ℝ) (a : E → E →L[ℝ] E) (w : E → ℝ),
      ‖ν‖ = 1 → ⟪z, ν⟫ = 0 → 0 < R →
      AEStronglyMeasurable a (volume.restrict (halfBall ν z (8 * R))) →
      IsUniformlyElliptic lam Λ a (halfBall ν z (8 * R)) →
      (∀ y ∈ halfBall ν z (8 * R), 0 ≤ w y) →
      IsConormalSolOn ν a 0 0 z (8 * R) w →
      ∀ x ∈ halfBall ν z R, ∀ x' ∈ halfBall ν z R, w x ≤ C * w x'

end Div

end BasicElliptic
