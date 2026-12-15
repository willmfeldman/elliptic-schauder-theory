module

public import BasicElliptic.Div.Interior.Main
public import BasicElliptic.Div.Boundary.Main
public import BasicElliptic.Div.Boundary.StrongToWeak
public import BasicElliptic.Div.Reflection
public import BasicElliptic.Div.Higher.Main
public import BasicElliptic.Div.Quasilinear.Main
public import BasicElliptic.Campanato.Holder
public import BasicElliptic.Nondiv.Interior.Main
public import BasicElliptic.Nondiv.Boundary.Main
public import BasicElliptic.Poly.Bridge
public import BasicElliptic.Div.Dirichlet.Main
public import BasicElliptic.Div.Dirichlet.StrongToWeak
public import BasicElliptic.Harmonic.Graph.Main
public import BasicElliptic.Div.Graph.Main
public import BasicElliptic.Div.Harnack.Main
public import BasicElliptic.Div.Harnack.Conormal

/-!
# Solution: the headline theorems (divergence and nondivergence form)

Discharges the challenge statements by the library theorems `Div.contDiffHolderOn_one_of_isWeakSolution E`, `Div.c1Holder_ball_estimate E`, `Div.contDiffHolderOn_one_halfBall_of_isConormalSolution E`, `Div.c1Holder_halfBall_estimate E`, `Div.isConormalSolOn_of_strong E`, `Div.isQuasilinearConormalSolOn_of_strong E`, `Div.IsConormalSolOn.evenReflect E`, `Div.contDiffHolderOn_two_halfBall_of_c1Holder_coeff E`, `fun k ↦ Div.contDiffOn_halfBall_of_quasilinear_conormal E k`, `Div.quasilinear_conormal_estimate E`, `holderOnWith_of_campanato (E := E) V`, `Nondiv.contDiffHolderOn_two_of_isSolution E`, `Nondiv.schauder_ball_estimate E`, `Nondiv.schauder_halfBall_conormal E`, `Nondiv.schauder_halfBall_dirichlet E`, `contDiffHolderOn_two_of_polyApprox E`, `Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution E`, `Div.c1Holder_halfBall_dirichlet_estimate E`, `Div.isDirichletSolOn_of_strong E`, `Graph.harmonic_c1Holder_graph`, `Graph.harmonic_dirichlet_graph`, `Div.c1Holder_graph_dirichlet E`, `Div.harnack_ball E`, `Div.conormal_harnack_halfBall E`, whose types are the
library's `…Statement` definitions (the two `Graph.` theorems have no `…Statement` form and are stated
in full in the library); the statements below are their unfolded forms.

## References

* L. A. Caffarelli, *Interior a priori estimates for solutions of fully non-linear equations*,
  Ann. of Math. (2) 130 (1989), no. 1, 189–213.
* S. Campanato, *Proprietà di hölderianità di alcune classi di funzioni*, Ann. Scuola Norm. Sup.
  Pisa (3) 17 (1963), 175–188.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, Pisa, 2012.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, reprint
  of the 1998 edition, Classics in Mathematics, Springer, 2001.
* D. Kinderlehrer, L. Nirenberg, *Regularity in free boundary problems*, Ann. Scuola Norm. Sup.
  Pisa Cl. Sci. (4) 4 (1977), no. 2, 373–391.
* G. M. Lieberman, *Oblique Derivative Problems for Elliptic Equations*, World Scientific, 2013.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set RealInnerProductSpace
open scoped NNReal Gradient

namespace BasicElliptic

/-- Challenge: **interior `C^{1,α}` regularity, divergence form** (Giaquinta–Martinazzi;
Gilbarg–Trudinger). A `C¹` weak solution of `-div (a ∇w - G) = f` on
an open `U`, with `a` uniformly elliptic (not necessarily symmetric) and `C^α`, `G ∈ C^α`, and `f`
bounded and measurable, is `C^{1,α}` on every closed ball in `U`. -/
theorem challenge_contDiffHolderOn_one_of_isWeakSolution
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (U : Set E) (lam Λ : ℝ) (Ka KG : ℝ≥0) (Mf : ℝ) (a : E → E →L[ℝ] E) (G : E → E)
      (f : E → ℝ) (w : E → ℝ),
      IsOpen U → 0 < lam → IsUniformlyElliptic lam Λ a U →
      HolderOnWith Ka α a U → HolderOnWith KG α G U →
      AEStronglyMeasurable f (volume.restrict U) → (∀ y ∈ U, |f y| ≤ Mf) →
      Div.IsWeakSolOn a G f U w →
      ∀ (z : E) (ρ : ℝ), closedBall z ρ ⊆ U → ContDiffHolderOn 1 α w (closedBall z ρ) :=
  Div.contDiffHolderOn_one_of_isWeakSolution E

/-- Challenge: **scaled interior `C^{1,α}` estimate, divergence form** (Giaquinta–Martinazzi, in
scaled form):
`r |∇w(x)| + r^{1+α} [∇w]_{α, B_{r/2}} ≤ C (osc_{B_r} w + r^{1+α} [G]_α + r² ‖f‖_∞)`, with
`C = C(E, α, lam, Λ, K)` whenever `[a]_{α, B_r} r^α ≤ K`. -/
theorem challenge_c1Holder_ball_estimate
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (lam Λ K : ℝ), 0 < lam →
    ∃ C : ℝ, ∀ (x : E) (r : ℝ) (Ka KG : ℝ≥0) (Mf : ℝ) (a : E → E →L[ℝ] E) (G : E → E)
      (f : E → ℝ) (w : E → ℝ),
      0 < r → IsUniformlyElliptic lam Λ a (ball x r) →
      HolderOnWith Ka α a (ball x r) → (Ka : ℝ) * r ^ (α : ℝ) ≤ K →
      HolderOnWith KG α G (ball x r) →
      AEStronglyMeasurable f (volume.restrict (ball x r)) → (∀ y ∈ ball x r, |f y| ≤ Mf) →
      ContinuousOn w (closedBall x r) → Div.IsWeakSolOn a G f (ball x r) w →
      r * ‖fderiv ℝ w x‖ +
          r ^ (1 + (α : ℝ)) * holderSeminormOn α (fderiv ℝ w) (closedBall x (r / 2)) ≤
        C * (regionOsc w (closedBall x r) + r ^ (1 + (α : ℝ)) * KG + r ^ 2 * Mf) :=
  Div.c1Holder_ball_estimate E

/-- Challenge: **conormal flat-boundary `C^{1,α}` regularity** (Giaquinta–Martinazzi;
Gilbarg–Trudinger (Dirichlet analogue); Lieberman, Chapter 4). A conormal weak
solution `w ∈ C¹(B_r⁺)` of `-div (a ∇w - G) = f` on the closed half ball `B_r⁺ = halfBall ν x r`
(the tests need not vanish on the flat part), with `a` symmetric, uniformly elliptic and `C^α`,
`G ∈ C^α`, and `f` bounded and measurable, is `C^{1,α}` on `B_{r/2}⁺`. The centre is arbitrary
with `-r < ⟪x, ν⟫`. -/
theorem challenge_contDiffHolderOn_one_halfBall_of_isConormalSolution
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (ν x : E) (r lam Λ : ℝ) (Ka KG : ℝ≥0) (Mf : ℝ) (a : E → E →L[ℝ] E) (G : E → E)
      (f : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → -r < ⟪x, ν⟫ → 0 < lam →
      IsUniformlyElliptic lam Λ a (halfBall ν x r) → IsSymmetricOn a (halfBall ν x r) →
      HolderOnWith Ka α a (halfBall ν x r) → HolderOnWith KG α G (halfBall ν x r) →
      AEStronglyMeasurable f (volume.restrict (halfBall ν x r)) →
      (∀ y ∈ halfBall ν x r, |f y| ≤ Mf) →
      Div.IsConormalSolOn ν a G f x r w →
      ContDiffHolderOn 1 α w (halfBall ν x (r / 2)) :=
  Div.contDiffHolderOn_one_halfBall_of_isConormalSolution E

/-- Challenge: **scaled conormal flat-boundary `C^{1,α}` estimate** (Giaquinta–Martinazzi, in scaled
form):
`r |∇w(x)| + r^{1+α} [∇w]_{α, B_{r/2}⁺} ≤ C (osc_{B_r⁺} w + r^{1+α} [G]_α + r ‖G‖_∞ + r² ‖f‖_∞)`,
with `C = C(E, α, lam, Λ, K)` whenever `[a]_{α, B_r⁺} r^α ≤ K`. The term `r ‖G‖_∞` accounts for the
inhomogeneous conormal datum `⟪G, ν⟫`. -/
theorem challenge_c1Holder_halfBall_estimate
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (lam Λ K : ℝ), 0 < lam →
    ∃ C : ℝ, ∀ (ν x : E) (r : ℝ) (Ka KG : ℝ≥0) (MG Mf : ℝ) (a : E → E →L[ℝ] E) (G : E → E)
      (f : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → -r < ⟪x, ν⟫ →
      IsUniformlyElliptic lam Λ a (halfBall ν x r) → IsSymmetricOn a (halfBall ν x r) →
      HolderOnWith Ka α a (halfBall ν x r) → (Ka : ℝ) * r ^ (α : ℝ) ≤ K →
      HolderOnWith KG α G (halfBall ν x r) → (∀ y ∈ halfBall ν x r, ‖G y‖ ≤ MG) →
      AEStronglyMeasurable f (volume.restrict (halfBall ν x r)) →
      (∀ y ∈ halfBall ν x r, |f y| ≤ Mf) →
      Div.IsConormalSolOn ν a G f x r w →
      r * ‖fderivWithin ℝ w (halfBall ν x r) x‖ +
          r ^ (1 + (α : ℝ)) *
            holderSeminormOn α (fderivWithin ℝ w (halfBall ν x r)) (halfBall ν x (r / 2)) ≤
        C * (regionOsc w (halfBall ν x r) + r ^ (1 + (α : ℝ)) * KG + r * MG + r ^ 2 * Mf) :=
  Div.c1Holder_halfBall_estimate E

/-- Challenge: **strong solutions are weak solutions, linear conormal problem**. Let
`B_r^+ = ball x r ∩ {⟪·, ν⟫ > 0}` (open). If `w ∈ C¹(halfBall ν x r) ∩ C²(B_r^+)`, `a, G` are
continuous on the closed half ball and `C¹` on `B_r^+`, `f` is integrable on the half ball,
`-div (a ∇w - G) = f` pointwise in `B_r^+`, and `⟪a ∇w - G, ν⟫ = 0` pointwise on
`ball x r ∩ flatPart ν`, then `w` is a conormal weak solution. -/
theorem challenge_isConormalSolOn_of_strong
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (ν x : E) (r : ℝ) (a : E → E →L[ℝ] E) (G : E → E) (f : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r →
      ContDiffOn ℝ 1 w (halfBall ν x r) → ContDiffOn ℝ 2 w (ball x r ∩ openHalfSpace ν) →
      ContinuousOn a (halfBall ν x r) → ContDiffOn ℝ 1 a (ball x r ∩ openHalfSpace ν) →
      ContinuousOn G (halfBall ν x r) → ContDiffOn ℝ 1 G (ball x r ∩ openHalfSpace ν) →
      IntegrableOn f (halfBall ν x r) →
      (∀ y ∈ ball x r ∩ openHalfSpace ν, -divergence (fun z ↦ a z (∇ w z) - G z) y = f y) →
      (∀ y ∈ ball x r ∩ flatPart ν,
        ⟪a y (gradientWithin w (halfBall ν x r) y) - G y, ν⟫ = 0) →
      Div.IsConormalSolOn ν a G f x r w :=
  Div.isConormalSolOn_of_strong E

/-- Challenge: **strong solutions are weak solutions, quasilinear conormal problem**. If
`w ∈ C¹(halfBall ν x r) ∩ C²(B_r^+)`, `Φ` is `C¹` on an open `U` containing
`∇w(halfBall ν x r)`, `div Φ(∇w) = 0` pointwise in `B_r^+` and `⟪Φ(∇w), ν⟫ = 0` pointwise on
`ball x r ∩ flatPart ν`, then `w` is a quasilinear conormal weak solution. -/
theorem challenge_isQuasilinearConormalSolOn_of_strong
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (ν x : E) (r : ℝ) (Φ : E → E) (U : Set E) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → IsOpen U →
      ContDiffOn ℝ 1 w (halfBall ν x r) → ContDiffOn ℝ 2 w (ball x r ∩ openHalfSpace ν) →
      ContDiffOn ℝ 1 Φ U → (∀ y ∈ halfBall ν x r, gradientWithin w (halfBall ν x r) y ∈ U) →
      (∀ y ∈ ball x r ∩ openHalfSpace ν, divergence (fun z ↦ Φ (∇ w z)) y = 0) →
      (∀ y ∈ ball x r ∩ flatPart ν, ⟪Φ (gradientWithin w (halfBall ν x r) y), ν⟫ = 0) →
      Div.IsQuasilinearConormalSolOn ν Φ x r w :=
  Div.isQuasilinearConormalSolOn_of_strong E

/-- Challenge: **even reflection with measurable coefficients**. Let the centre `x` lie on the flat
part and let `w` be a conormal weak solution on `halfBall ν x r` with `a`, `G`, `f` bounded and
measurable (no continuity, no symmetry). Then the even reflection `w ∘ fold ν` is a weak solution
on the full ball `ball x r`, with gradient field the reflected gradient, for the reflected data
`reflectCoeff ν a` (`R a(R·) R` below the plane, `R = reflect ν`), `reflectField ν G` and
`f ∘ fold ν`. -/
theorem challenge_isConormalSolOn_evenReflect
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (ν x : E) (r Λ MG Mf : ℝ) (a : E → E →L[ℝ] E) (G : E → E) (f : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → ⟪x, ν⟫ = 0 →
      AEStronglyMeasurable a (volume.restrict (halfBall ν x r)) →
      (∀ y ∈ halfBall ν x r, ‖a y‖ ≤ Λ) →
      AEStronglyMeasurable G (volume.restrict (halfBall ν x r)) →
      (∀ y ∈ halfBall ν x r, ‖G y‖ ≤ MG) →
      AEStronglyMeasurable f (volume.restrict (halfBall ν x r)) →
      (∀ y ∈ halfBall ν x r, |f y| ≤ Mf) →
      Div.IsConormalSolOn ν a G f x r w →
      Div.IsWeakSolOnField (reflectCoeff ν a) (reflectField ν G) (evenExt ν f) (ball x r)
        (evenExt ν w) (reflectField ν (gradientWithin w (halfBall ν x r))) :=
  Div.IsConormalSolOn.evenReflect E

/-- Challenge: **linear conormal `C^{2,α}` regularity** (Giaquinta–Martinazzi;
Gilbarg–Trudinger, by analogy). With `a` symmetric, uniformly elliptic and
`C^{1,α}`, `G ∈ C^{1,α}` and `f ∈ C^α` on the closed half ball, a conormal weak solution
`w ∈ C¹(B_r⁺)` is `C^{2,α}` on `B_{r/2}⁺`. -/
theorem challenge_contDiffHolderOn_two_halfBall_of_c1Holder_coeff
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (ν x : E) (r lam Λ : ℝ) (Kf : ℝ≥0) (a : E → E →L[ℝ] E) (G : E → E) (f : E → ℝ)
      (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → -r < ⟪x, ν⟫ → 0 < lam →
      IsUniformlyElliptic lam Λ a (halfBall ν x r) → IsSymmetricOn a (halfBall ν x r) →
      ContDiffHolderOn 1 α a (halfBall ν x r) → ContDiffHolderOn 1 α G (halfBall ν x r) →
      HolderOnWith Kf α f (halfBall ν x r) →
      Div.IsConormalSolOn ν a G f x r w →
      ContDiffHolderOn 2 α w (halfBall ν x (r / 2)) :=
  Div.contDiffHolderOn_two_halfBall_of_c1Holder_coeff E

/-- Challenge: **quasilinear conormal regularity** (the type of conclusion of
Kinderlehrer–Nirenberg 1977; Giaquinta–Martinazzi). Let `Φ` be `C^{k+1}` on an open convex
`U`, with `DΦ` uniformly elliptic (lower bound `lam > 0`) and symmetric on `U`. If
`w ∈ C¹(halfBall ν x r)` is a quasilinear conormal weak solution of `div Φ(∇w) = 0` with
`∇w(halfBall ν x r) ⊆ U`, then `w` is `C^{k+1}` on `halfBall ν x (r/2)`. -/
theorem challenge_contDiffOn_halfBall_of_quasilinear_conormal
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (k : ℕ) (ν x : E) (r : ℝ) (Φ : E → E) (U : Set E) (lam : ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → -r < ⟪x, ν⟫ → IsOpen U → Convex ℝ U → 0 < lam →
      ContDiffOn ℝ (k + 1 : ℕ) Φ U →
      (∀ p ∈ U, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ Φ p ξ, ξ⟫) →
      (∀ p ∈ U, (fderiv ℝ Φ p : E →ₗ[ℝ] E).IsSymmetric) →
      (∀ y ∈ halfBall ν x r, gradientWithin w (halfBall ν x r) y ∈ U) →
      Div.IsQuasilinearConormalSolOn ν Φ x r w →
      ContDiffOn ℝ (k + 1 : ℕ) w (halfBall ν x (r / 2)) :=
  fun k ↦ Div.contDiffOn_halfBall_of_quasilinear_conormal E k

/-- Challenge: **scaled quasilinear conormal estimate** (Giaquinta–Martinazzi,
applied to the derivative equations). Fix a unit `ν` and `Φ ∈ C²(U)` with `U` open, `0 ∈ U`, and
`DΦ` uniformly elliptic and symmetric on `U`. There are `η > 0` and `C` such that every
quasilinear conormal weak solution `w ∈ C¹(halfBall ν x r)` with `|∇w| ≤ η` on the half ball
satisfies, at the centre, `r |∇w(x)| ≤ C osc w` and `r² |D²w(x)| ≤ C osc w` (derivatives within
the closed half ball). -/
theorem challenge_quasilinear_conormal_estimate
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (ν : E) (Φ : E → E) (U : Set E) (lam : ℝ),
      ‖ν‖ = 1 → IsOpen U → (0 : E) ∈ U → 0 < lam →
      ContDiffOn ℝ 2 Φ U →
      (∀ p ∈ U, ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ Φ p ξ, ξ⟫) →
      (∀ p ∈ U, (fderiv ℝ Φ p : E →ₗ[ℝ] E).IsSymmetric) →
      ∃ η > 0, ∃ C : ℝ, ∀ (x : E) (r : ℝ) (w : E → ℝ),
        0 < r → -r < ⟪x, ν⟫ →
        Div.IsQuasilinearConormalSolOn ν Φ x r w →
        (∀ y ∈ halfBall ν x r, ‖gradientWithin w (halfBall ν x r) y‖ ≤ η) →
        r * ‖fderivWithin ℝ w (halfBall ν x r) x‖ ≤ C * regionOsc w (halfBall ν x r) ∧
          r ^ 2 * ‖fderivWithin ℝ (fderivWithin ℝ w (halfBall ν x r)) (halfBall ν x r) x‖ ≤
            C * regionOsc w (halfBall ν x r) :=
  Div.quasilinear_conormal_estimate E

/-- Challenge: **Campanato's characterization of Hölder continuity** (Campanato 1963;
Giaquinta–Martinazzi), on closed half balls `S = halfBall ν x R` with `⟪x, ν⟫ ≥ 0`
(this includes closed balls: take `⟪x, ν⟫ ≥ R`). If `F` is continuous on `S` and its mean square
oscillation over `ball p ρ ∩ S` is at most `M² ρ^{2α}` for all `p ∈ S` and `ρ ∈ (0, R]`, then `F`
is `α`-Hölder on `S` with constant `C M`, `C = C(E, α)`. -/
theorem challenge_holderOnWith_of_campanato
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] :
    ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C : ℝ, ∀ (ν x : E) (R M : ℝ) (F : E → V),
      ‖ν‖ = 1 → 0 < R → 0 ≤ ⟪x, ν⟫ → 0 ≤ M → ContinuousOn F (halfBall ν x R) →
      (∀ p ∈ halfBall ν x R, ∀ ρ ∈ Ioc 0 R,
        ⨍ y in ball p ρ ∩ halfBall ν x R, ‖F y - ⨍ z in ball p ρ ∩ halfBall ν x R, F z‖ ^ 2 ≤
          M ^ 2 * ρ ^ (2 * α)) →
      ∀ p ∈ halfBall ν x R, ∀ q ∈ halfBall ν x R, ‖F p - F q‖ ≤ C * M * dist p q ^ α :=
  holderOnWith_of_campanato (E := E) V

/-- Challenge: **interior Schauder regularity, nondivergence form** (Gilbarg–Trudinger; Caffarelli
1989). A `C²` solution of `tr (a D²w) + ⟪b, ∇w⟫ = f` on an open
`U`, with `a` uniformly elliptic and `a, b, f ∈ C^α`, is `C^{2,α}` on every closed ball in `U`. -/
theorem challenge_contDiffHolderOn_two_of_isSolution
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (U : Set E) (lam Λ : ℝ) (Ka Kb Kf : ℝ≥0) (a : E → E →L[ℝ] E) (b : E → E) (f : E → ℝ)
      (w : E → ℝ),
      IsOpen U → 0 < lam → IsUniformlyElliptic lam Λ a U →
      HolderOnWith Ka α a U → HolderOnWith Kb α b U → HolderOnWith Kf α f U →
      Nondiv.IsSolOn a b f U w →
      ∀ (z : E) (ρ : ℝ), closedBall z ρ ⊆ U → ContDiffHolderOn 2 α w (closedBall z ρ) :=
  Nondiv.contDiffHolderOn_two_of_isSolution E

/-- Challenge: **scaled interior Schauder estimate, nondivergence form** (Gilbarg–Trudinger, in
scaled form):
`r² |D²w(x)| + r^{2+α} [D²w]_{α, B_{r/2}} ≤ C (osc_{B_r} w + r² ‖f‖_∞ + r^{2+α} [f]_α)`, with
`C = C(E, α, lam, Λ, K)` whenever `[a]_α r^α ≤ K` and `r ‖b‖_∞ + r^{1+α} [b]_α ≤ K`. -/
theorem challenge_schauder_ball_estimate
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (lam Λ K : ℝ), 0 < lam →
    ∃ C : ℝ, ∀ (x : E) (r : ℝ) (Ka Kb Kf : ℝ≥0) (Mb Mf : ℝ) (a : E → E →L[ℝ] E) (b : E → E)
      (f : E → ℝ) (w : E → ℝ),
      0 < r → IsUniformlyElliptic lam Λ a (ball x r) →
      HolderOnWith Ka α a (ball x r) → (Ka : ℝ) * r ^ (α : ℝ) ≤ K →
      HolderOnWith Kb α b (ball x r) → (∀ y ∈ ball x r, ‖b y‖ ≤ Mb) →
      r * Mb + r ^ (1 + (α : ℝ)) * Kb ≤ K →
      HolderOnWith Kf α f (ball x r) → (∀ y ∈ ball x r, |f y| ≤ Mf) →
      ContinuousOn w (closedBall x r) → Nondiv.IsSolOn a b f (ball x r) w →
      r ^ 2 * ‖iteratedFDeriv ℝ 2 w x‖ +
          r ^ (2 + (α : ℝ)) * holderSeminormOn α (iteratedFDeriv ℝ 2 w) (closedBall x (r / 2)) ≤
        C * (regionOsc w (closedBall x r) + r ^ 2 * Mf + r ^ (2 + (α : ℝ)) * Kf) :=
  Nondiv.schauder_ball_estimate E

/-- Challenge: **flat-boundary Schauder regularity, conormal-compatible condition**
(Gilbarg–Trudinger, flat case). Let the centre lie on the flat part, `a` be
symmetric, uniformly elliptic and `C^α`, `b, f ∈ C^α` on the closed half ball, and let
`w ∈ C²(halfBall ν x r)` solve `tr (a D²w) + ⟪b, ∇w⟫ = f` with `⟪a ν, ∇w⟫ = γ` on the flat part,
where `a ν` (through a `C^{1,α}` field `β` agreeing with it on the flat part) and `γ` are
`C^{1,α}`. Then `w ∈ C^{2,α}(halfBall ν x (r/2))`. -/
theorem challenge_schauder_halfBall_conormal
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (ν x : E) (r lam Λ : ℝ) (Ka Kb Kf : ℝ≥0) (a : E → E →L[ℝ] E) (b : E → E) (f : E → ℝ)
      (β : E → E) (γ : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → ⟪x, ν⟫ = 0 → 0 < lam →
      IsUniformlyElliptic lam Λ a (halfBall ν x r) → IsSymmetricOn a (halfBall ν x r) →
      HolderOnWith Ka α a (halfBall ν x r) → HolderOnWith Kb α b (halfBall ν x r) →
      HolderOnWith Kf α f (halfBall ν x r) →
      ContDiffHolderOn 1 α β (halfBall ν x r) →
      (∀ y ∈ halfBall ν x r ∩ flatPart ν, β y = a y ν) →
      ContDiffHolderOn 1 α γ (halfBall ν x r) →
      Nondiv.IsSolOn a b f (halfBall ν x r) w → Nondiv.HasConormalBC ν a γ (halfBall ν x r) w →
      ContDiffHolderOn 2 α w (halfBall ν x (r / 2)) :=
  Nondiv.schauder_halfBall_conormal E

/-- Challenge: **flat-boundary Schauder regularity, Dirichlet condition** (Gilbarg–Trudinger, flat
case). Let the centre lie on the flat part, `a` be uniformly
elliptic and `C^α`, `b, f ∈ C^α` on the closed half ball, `g ∈ C^{2,α}(halfBall ν x r)`, and let
`w ∈ C²(halfBall ν x r)` solve `tr (a D²w) + ⟪b, ∇w⟫ = f` with `w = g` on the flat part. Then
`w ∈ C^{2,α}(halfBall ν x (r/2))`. -/
theorem challenge_schauder_halfBall_dirichlet
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (ν x : E) (r lam Λ : ℝ) (Ka Kb Kf : ℝ≥0) (a : E → E →L[ℝ] E) (b : E → E) (f : E → ℝ)
      (g : E → ℝ) (w : E → ℝ),
      ‖ν‖ = 1 → 0 < r → ⟪x, ν⟫ = 0 → 0 < lam →
      IsUniformlyElliptic lam Λ a (halfBall ν x r) →
      HolderOnWith Ka α a (halfBall ν x r) → HolderOnWith Kb α b (halfBall ν x r) →
      HolderOnWith Kf α f (halfBall ν x r) →
      ContDiffHolderOn 2 α g (halfBall ν x r) →
      Nondiv.IsSolOn a b f (halfBall ν x r) w → Nondiv.HasDirichletBC ν g (halfBall ν x r) w →
      ContDiffHolderOn 2 α w (halfBall ν x (r / 2)) :=
  Nondiv.schauder_halfBall_dirichlet E

/-- Challenge: **polynomial approximation implies `C^{2,α}` on a convex body** (Caffarelli 1989;
Gilbarg–Trudinger, in pointwise form). Let `S` be convex and bounded with nonempty interior.
If at every `p ∈ S` there is a quadratic polynomial `P0 p + P1 p (q - p) + ½ P2 p (q - p) (q - p)`
with `|u q - (…)| ≤ A |q - p|^{2+α}` for `q ∈ S`, `|q - p| < ρ₀`, then `u ∈ C^{2,α}(S)`
(derivatives within `S`) and `Du = P1` on `S`. -/
theorem challenge_contDiffHolderOn_two_of_polyApprox
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ (S : Set E) (u : E → ℝ) (P0 : E → ℝ) (P1 : E → E →L[ℝ] ℝ) (P2 : E → E →L[ℝ] E →L[ℝ] ℝ)
      (A ρ₀ : ℝ),
      Convex ℝ S → Bornology.IsBounded S → (interior S).Nonempty → 0 < ρ₀ →
      (∀ p ∈ S, ∀ q ∈ S, dist q p < ρ₀ →
        |u q - (P0 p + P1 p (q - p) + (1 / 2 : ℝ) * P2 p (q - p) (q - p))| ≤
          A * dist q p ^ (2 + (α : ℝ))) →
      ContDiffHolderOn 2 α u S ∧ ∀ p ∈ S, fderivWithin ℝ u S p = P1 p :=
  contDiffHolderOn_two_of_polyApprox E

/-- Challenge: **Dirichlet flat-boundary `C^{1,α}` regularity, divergence form** (Giaquinta–Martinazzi;
Gilbarg–Trudinger Thm 8.33, in the `C¹`-weak setting). A Dirichlet weak solution `w ∈ C¹(B_r⁺)` of
`-div (a ∇w - G) = f` with `w = g` on the flat part, `a` uniformly elliptic (not necessarily
symmetric) and `C^α`, `G ∈ C^α`, `f` bounded and measurable, and `g ∈ C^{1,α}(B_r⁺)`, is `C^{1,α}`
on `B_{r/2}⁺`. -/
theorem challenge_c1Holder_halfBall_dirichlet
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 →
  ∀ (ν x : E) (r lam Λ : ℝ) (Ka KG : ℝ≥0) (Mf : ℝ) (a : E → E →L[ℝ] E) (G : E → E)
    (f g w : E → ℝ),
    ‖ν‖ = 1 → 0 < r → -r < ⟪x, ν⟫ → 0 < lam →
    IsUniformlyElliptic lam Λ a (halfBall ν x r) →
    HolderOnWith Ka α a (halfBall ν x r) → HolderOnWith KG α G (halfBall ν x r) →
    AEStronglyMeasurable f (volume.restrict (halfBall ν x r)) →
    (∀ y ∈ halfBall ν x r, |f y| ≤ Mf) →
    ContDiffHolderOn 1 α g (halfBall ν x r) →
    Div.IsDirichletSolOn ν a G f g x r w →
    ContDiffHolderOn 1 α w (halfBall ν x (r / 2)) :=
  Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution E

/-- Challenge: **scaled Dirichlet flat-boundary `C^{1,α}` estimate, divergence form**
(Giaquinta–Martinazzi, scaled):
`r |∇w(x)| + r^{1+α} [∇w]_{α, B_{r/2}⁺}
  ≤ C (osc_{B_r⁺} w + r^{1+α} [G]_α + r^{1+α} [∇g]_α + r ‖∇g‖_∞ + r² ‖f‖_∞)`,
with `C = C(E, α, lam, Λ, K)` whenever `[a]_{α, B_r⁺} r^α ≤ K`. -/
theorem challenge_c1Holder_halfBall_dirichlet_estimate
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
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
    Div.IsDirichletSolOn ν a G f g x r w →
    r * ‖fderivWithin ℝ w (halfBall ν x r) x‖ +
        r ^ (1 + (α : ℝ)) *
          holderSeminormOn α (fderivWithin ℝ w (halfBall ν x r)) (halfBall ν x (r / 2)) ≤
      C * (regionOsc w (halfBall ν x r) + r ^ (1 + (α : ℝ)) * KG +
        r ^ (1 + (α : ℝ)) * Kg + r * Mg + r ^ 2 * Mf) :=
  Div.c1Holder_halfBall_dirichlet_estimate E

/-- Challenge: **strong ⇒ weak, linear Dirichlet problem**. If `w ∈ C¹(halfBall ν x r) ∩ C²(B_r⁺)`
(open half ball), `a, G` are continuous on the closed half ball and `C¹` on the open one, `f` is
integrable on the half ball, `-div (a ∇w - G) = f` pointwise in the open half ball and `w = g` on
the flat part, then `w` is a Dirichlet weak solution. -/
theorem challenge_isDirichletSolOn_of_strong
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∀ (ν x : E) (r : ℝ) (a : E → E →L[ℝ] E) (G : E → E) (f g w : E → ℝ),
    ‖ν‖ = 1 → 0 < r →
    ContDiffOn ℝ 1 w (halfBall ν x r) → ContDiffOn ℝ 2 w (ball x r ∩ openHalfSpace ν) →
    ContinuousOn a (halfBall ν x r) → ContDiffOn ℝ 1 a (ball x r ∩ openHalfSpace ν) →
    ContinuousOn G (halfBall ν x r) → ContDiffOn ℝ 1 G (ball x r ∩ openHalfSpace ν) →
    IntegrableOn f (halfBall ν x r) →
    (∀ y ∈ ball x r ∩ openHalfSpace ν, -divergence (fun z ↦ a z (∇ w z) - G z) y = f y) →
    (∀ y ∈ halfBall ν x r ∩ flatPart ν, w y = g y) →
    Div.IsDirichletSolOn ν a G f g x r w :=
  Div.isDirichletSolOn_of_strong E

/-- Challenge: **boundary `C^{1,α}` regularity and estimate for harmonic functions above a
`C^{1,α}` graph** (Gilbarg–Trudinger Cor. 8.36 shape, continuous solutions). There is
`C = C(E, α, K, L)` such that if `u` is continuous on `closure (supergraph e f) ∩ closedBall x₀ r`,
harmonic in `supergraph e f ∩ ball x₀ r` and equal to `g` on the graph, then on
`S = closure (supergraph e f) ∩ closedBall x₀ (r / 2)` the within-`T` derivative
(`T = closure (supergraph e f) ∩ ball x₀ r`) is a derivative, is continuous and `α`-Hölder, and
`r ‖Du‖ + r^{1+α} [Du]_α ≤ C (osc u + r Mg' + r^{1+α} Mg)`. -/
theorem challenge_harmonic_c1Holder_graph
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (K L : ℝ), 0 ≤ K → 0 ≤ L →
    ∃ C : ℝ, ∀ (e x₀ : E) (r : ℝ) (f g u : E → ℝ) (Mf Mg : ℝ≥0) (Mg' : ℝ),
      ‖e‖ = 1 → 0 < r → Differentiable ℝ f → HolderWith Mf α (fderiv ℝ f) →
      (∀ y, ‖fderiv ℝ f y‖ ≤ L) → (Mf : ℝ) * r ^ (α : ℝ) ≤ K →
      Differentiable ℝ g → HolderWith Mg α (fderiv ℝ g) →
      (∀ y ∈ closedBall x₀ r, ‖fderiv ℝ g y‖ ≤ Mg') →
      ContinuousOn u (closure (Graph.supergraph e f) ∩ closedBall x₀ r) →
      InnerProductSpace.HarmonicOnNhd u (Graph.supergraph e f ∩ ball x₀ r) →
      (∀ y ∈ Graph.graph e f ∩ ball x₀ r, u y = g y) →
      let S := closure (Graph.supergraph e f) ∩ closedBall x₀ (r / 2)
      let T := closure (Graph.supergraph e f) ∩ ball x₀ r
      (∀ p ∈ S, HasFDerivWithinAt u (fderivWithin ℝ u T p) T p) ∧
      ContinuousOn (fderivWithin ℝ u T) S ∧
      (∃ H : ℝ≥0, HolderOnWith H α (fderivWithin ℝ u T) S) ∧
      ∀ p ∈ S, r * ‖fderivWithin ℝ u T p‖ +
          r ^ (1 + (α : ℝ)) * holderSeminormOn α (fderivWithin ℝ u T) S ≤
        C * (regionOsc u (closure (Graph.supergraph e f) ∩ closedBall x₀ r) + r * Mg' +
          r ^ (1 + (α : ℝ)) * Mg) :=
  fun α hα0 hα1 K L hK hL ↦ Graph.harmonic_c1Holder_graph α hα0 hα1 K L hK hL

/-- Challenge: **Dirichlet problem with `C^{1,α}` regularity at graph portions of the boundary.**
There is `C = C(E, α, K, L)` such that: if `U` is bounded, open, with a uniform exterior sphere,
and `g` is Lipschitz on `closure U`, then there is `h`, continuous on `closure U`, harmonic in `U`,
with `h = g` on `frontier U`, which at every graph portion
`U ∩ ball x₀ R = supergraph e f ∩ ball x₀ R` (`r < R`) where `g` has `α`-Hölder derivative
satisfies the conclusion of the previous challenge on `ball x₀ r`. -/
theorem challenge_harmonic_dirichlet_graph
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∀ (α : ℝ≥0), 0 < α → α < 1 → ∀ (K L : ℝ), 0 ≤ K → 0 ≤ L →
    ∃ C : ℝ, ∀ (U : Set E) (g : E → ℝ) (Kg : ℝ≥0), IsOpen U → Bornology.IsBounded U →
      UniformExteriorSphereOn U → LipschitzOnWith Kg g (closure U) →
      ∃ h : E → ℝ, ContinuousOn h (closure U) ∧ InnerProductSpace.HarmonicOnNhd h U ∧
        (∀ x ∈ frontier U, h x = g x) ∧
        ∀ (e x₀ : E) (r R : ℝ) (f : E → ℝ) (Mf Mg : ℝ≥0) (Mg' : ℝ),
          r < R → U ∩ ball x₀ R = Graph.supergraph e f ∩ ball x₀ R →
          ‖e‖ = 1 → 0 < r → Differentiable ℝ f → HolderWith Mf α (fderiv ℝ f) →
          (∀ y, ‖fderiv ℝ f y‖ ≤ L) → (Mf : ℝ) * r ^ (α : ℝ) ≤ K →
          Differentiable ℝ g → HolderWith Mg α (fderiv ℝ g) →
          (∀ y ∈ closedBall x₀ r, ‖fderiv ℝ g y‖ ≤ Mg') →
          let S := closure (Graph.supergraph e f) ∩ closedBall x₀ (r / 2)
          let T := closure (Graph.supergraph e f) ∩ ball x₀ r
          (∀ p ∈ S, HasFDerivWithinAt h (fderivWithin ℝ h T p) T p) ∧
          ContinuousOn (fderivWithin ℝ h T) S ∧
          (∃ H : ℝ≥0, HolderOnWith H α (fderivWithin ℝ h T) S) ∧
          ∀ p ∈ S, r * ‖fderivWithin ℝ h T p‖ +
              r ^ (1 + (α : ℝ)) * holderSeminormOn α (fderivWithin ℝ h T) S ≤
            C * (regionOsc h (closure (Graph.supergraph e f) ∩ closedBall x₀ r) + r * Mg' +
              r ^ (1 + (α : ℝ)) * Mg) :=
  fun α hα0 hα1 K L hK hL ↦ Graph.harmonic_dirichlet_graph α hα0 hα1 K L hK hL

/-- Challenge: **Dirichlet `C^{1,α}` regularity and scaled estimate up to a `C^{1,α}` graph
portion, divergence form** (Gilbarg–Trudinger Cor. 8.36 shape, for `C¹` weak solutions). On
`T = closure (supergraph e γ) ∩ ball x r` (nonempty), with `γ ∈ C^{1,α}` of slope `≤ L` and
`[∇γ]_α r^α ≤ Kγ`: `∇w` is `α`-Hölder on `S = closure (supergraph e γ) ∩ closedBall x (r/2)`, and
`r |∇w| ≤ C Z` on `S`, `r^{1+α} [∇w]_{α,S} ≤ C Z`, where
`Z = osc_T w + r^{1+α} ([G]_α + [∇g]_α) + r (‖G‖_∞ + ‖∇g‖_∞) + r² ‖f‖_∞`. -/
theorem challenge_c1Holder_graph_dirichlet
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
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
      Div.IsGraphDirichletSolOn e γ a G f g x r w →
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
          r ^ (1 + (α : ℝ)) * (KG + Kg) + r * (MG + Mg) + r ^ 2 * Mf) :=
  Div.c1Holder_graph_dirichlet E

/-- Challenge: **Moser's Harnack inequality** (Moser 1961; Gilbarg–Trudinger Thm 8.20 with the
structure condition (8.85) and `d = 0`). A nonnegative Lipschitz weak solution of
`-div (a ∇w + w b) = ⟪c, ∇w⟫` on `B_{4R}(z)`, with `a` measurable and uniformly elliptic (not
necessarily symmetric) and `b`, `c` measurable with `|b|, |c| ≤ ν / R`, satisfies `w x ≤ C w x'`
for `x, x' ∈ B_R(z)`, with `C` depending only on `finrank ℝ E`, `lam`, `Λ` and `ν`. Here `F` is
the gradient of `w` almost everywhere; the Lipschitz and boundedness hypotheses are qualitative. -/
theorem challenge_harnack_ball
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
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
        Div.IsWeakSolOnField a (fun y ↦ -(w y • b y)) (fun y ↦ ⟪c y, F y⟫) (ball z (4 * R)) w F →
        ∀ x ∈ ball z R, ∀ x' ∈ ball z R, w x ≤ C * w x' :=
  Div.harnack_ball E

/-- Challenge: **Harnack's inequality for the conormal problem on a half ball.** A nonnegative
conormal weak solution `w ∈ C¹` of `-div (a ∇w) = 0` on the closed half ball `halfBall ν z (8R)`
(centre on the flat part, tests not vanishing on it), with `a` measurable and uniformly elliptic
(not necessarily symmetric), satisfies `w x ≤ C w x'` for `x, x' ∈ halfBall ν z R`, with `C`
depending only on `finrank ℝ E`, `lam` and `Λ`. -/
theorem challenge_conormal_harnack_halfBall
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    2 ≤ Module.finrank ℝ E → ∀ {lam Λ : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ (ν z : E) (R : ℝ) (a : E → E →L[ℝ] E) (w : E → ℝ),
        ‖ν‖ = 1 → ⟪z, ν⟫ = 0 → 0 < R →
        AEStronglyMeasurable a (volume.restrict (halfBall ν z (8 * R))) →
        IsUniformlyElliptic lam Λ a (halfBall ν z (8 * R)) →
        (∀ y ∈ halfBall ν z (8 * R), 0 ≤ w y) →
        Div.IsConormalSolOn ν a 0 0 z (8 * R) w →
        ∀ x ∈ halfBall ν z R, ∀ x' ∈ halfBall ν z R, w x ≤ C * w x' :=
  Div.conormal_harnack_halfBall E

end BasicElliptic
