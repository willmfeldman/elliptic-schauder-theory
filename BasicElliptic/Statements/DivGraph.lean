/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Graph
public import BasicElliptic.Defs.Elliptic
public import BasicElliptic.Defs.Holder
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Headline statement: divergence form, Dirichlet condition on a `C^{1,α}` graph portion

The region is `T = closure (supergraph e γ) ∩ ball x r` above the graph of a `C^{1,α}` function
`γ` over `e^⊥`; the conclusion is on `S = closure (supergraph e γ) ∩ closedBall x (r / 2)`, with
derivatives within `T`. Proved by boundary flattening from the flat Dirichlet
theory in `Statements/DivDirichlet.lean`.

## References

* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001.
* [GM] M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, Pisa, 2012.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set RealInnerProductSpace
open scoped NNReal

namespace BasicElliptic

namespace Div

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Dirichlet `C^{1,α}` regularity and scaled estimate up to a `C^{1,α}` graph portion,
divergence form** (GT Cor 8.36 shape, for `C¹` weak solutions). Let `γ` be `C^{1,α}` with slope
`≤ L` and `[∇γ]_α r^α ≤ Kγ`, `a` uniformly elliptic (not necessarily symmetric) and `C^α` with
`[a]_α r^α ≤ K`, `G ∈ C^α`, `f` bounded and measurable, `g ∈ C^{1,α}`. A Dirichlet weak solution
`w ∈ C¹(T)`, continuous up to the sphere (so that `osc_T w` is finite), with `w = g` on the
graph has `∇w` (within `T`) `α`-Hölder on `S`, and (for nonempty `T`)
`r |∇w| ≤ C Z` on `S`, `r^{1+α} [∇w]_{α,S} ≤ C Z`, where
`Z = osc_T w + r^{1+α} ([G]_α + [∇g]_α) + r (‖G‖_∞ + ‖∇g‖_∞) + r² ‖f‖_∞` and
`C = C(E, α, lam, Λ, K, L, Kγ)`. -/
def C1HolderGraphDirichletStatement : Prop :=
  ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (lam Λ K L Kγ : ℝ), 0 < lam →
  ∃ C : ℝ, ∀ (e x : E) (r : ℝ) (γ : E → ℝ) (Mγ Ka KG Kg : ℝ≥0) (MG Mg Mf : ℝ)
    (a : E → E →L[ℝ] E) (G : E → E) (f g w : E → ℝ),
    ‖e‖ = 1 → 0 < r →
    ContDiff ℝ 1 γ → HolderWith Mγ α (fderiv ℝ γ) → (∀ y, ‖fderiv ℝ γ y‖ ≤ L) →
    (Mγ : ℝ) * r ^ (α : ℝ) ≤ Kγ →
    IsUniformlyElliptic lam Λ a (closure (Graph.supergraph e γ) ∩ ball x r) →
    HolderOnWith Ka α a (closure (Graph.supergraph e γ) ∩ ball x r) →
    (Ka : ℝ) * r ^ (α : ℝ) ≤ K →
    HolderOnWith KG α G (closure (Graph.supergraph e γ) ∩ ball x r) →
    (∀ y ∈ closure (Graph.supergraph e γ) ∩ ball x r, ‖G y‖ ≤ MG) →
    AEStronglyMeasurable f (volume.restrict (closure (Graph.supergraph e γ) ∩ ball x r)) →
    (∀ y ∈ closure (Graph.supergraph e γ) ∩ ball x r, |f y| ≤ Mf) →
    ContDiff ℝ 1 g → HolderWith Kg α (fderiv ℝ g) → (∀ y ∈ ball x r, ‖fderiv ℝ g y‖ ≤ Mg) →
    ContinuousOn w (closure (Graph.supergraph e γ) ∩ closedBall x r) →
    IsGraphDirichletSolOn e γ a G f g x r w →
    (closure (Graph.supergraph e γ) ∩ ball x r).Nonempty →
    (∃ H : ℝ≥0, HolderOnWith H α
      (fderivWithin ℝ w (closure (Graph.supergraph e γ) ∩ ball x r))
      (closure (Graph.supergraph e γ) ∩ closedBall x (r / 2))) ∧
    (∀ y ∈ closure (Graph.supergraph e γ) ∩ closedBall x (r / 2),
      r * ‖fderivWithin ℝ w (closure (Graph.supergraph e γ) ∩ ball x r) y‖ ≤
        C * (regionOsc w (closure (Graph.supergraph e γ) ∩ ball x r) +
          r ^ (1 + (α : ℝ)) * (KG + Kg) + r * (MG + Mg) + r ^ 2 * Mf)) ∧
    r ^ (1 + (α : ℝ)) *
        holderSeminormOn α (fderivWithin ℝ w (closure (Graph.supergraph e γ) ∩ ball x r))
          (closure (Graph.supergraph e γ) ∩ closedBall x (r / 2)) ≤
      C * (regionOsc w (closure (Graph.supergraph e γ) ∩ ball x r) +
        r ^ (1 + (α : ℝ)) * (KG + Kg) + r * (MG + Mg) + r ^ 2 * Mf)

end Div

end BasicElliptic
