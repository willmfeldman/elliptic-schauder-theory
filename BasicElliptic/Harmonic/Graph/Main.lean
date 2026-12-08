/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.Graph.Glue
public import BasicElliptic.Harmonic.Graph.Iterate
public import BasicElliptic.Harmonic.DirichletExterior

/-!
# Boundary `C^{1,α}` regularity for harmonic functions above a `C^{1,α}` graph

Let `E` be a finite-dimensional real inner product space, `‖e‖ = 1`, `0 < α < 1`, and let `f`
have an `α`-Hölder derivative (`Mf r^α ≤ K`, `‖Df‖ ≤ L`). Put
`D̄ = closure (supergraph e f) ∩ closedBall x₀ r`, `T = closure (supergraph e f) ∩ ball x₀ r` and
`S = closure (supergraph e f) ∩ closedBall x₀ (r / 2)`.

* `BasicElliptic.Graph.harmonic_c1Holder_graph` (GT Cor. 8.36 shape, for continuous harmonic
  functions): if `u` is continuous on `D̄`, harmonic in `supergraph e f ∩ ball x₀ r` and equal on
  the graph to data `g` with `α`-Hölder derivative (`[Dg]_α ≤ Mg`, `‖Dg‖ ≤ Mg'` on the ball),
  then `u` is differentiable within `T` at every point of `S`, `fderivWithin ℝ u T` is continuous
  and `α`-Hölder on `S`, and
  `r ‖Du(p)‖ + r^{1+α} [Du]_{α,S} ≤ C (osc_{D̄} u + r Mg' + r^{1+α} Mg)`, `C = C(E, α, K, L)`.
* `BasicElliptic.Graph.harmonic_dirichlet_graph`: for `U` bounded, open, with a uniform exterior
  sphere and Lipschitz data `g`, the Perron solution `h` of the Dirichlet problem has the above
  regularity and estimate at every graph portion `U ∩ ball x₀ R = supergraph e f ∩ ball x₀ R`
  (`r < R`) of the boundary where `g` has `α`-Hölder derivative.

## Proof

The oscillation `O = osc_{D̄} u` is finite since `D̄` is compact. `exists_boundary_expansion`
gives, at every graph point `y`, a slope `Λ y` with a `(1 + α)`-expansion on
`closure (supergraph e f) ∩ ball y (c r)` and `‖Λ y - Dg(y)‖ ≤ C A r^α`, where
`A = C (O + r Mg' + r^{1+α} Mg) / r^{1+α}` (a sup-norm improvement-of-flatness iteration).
`c1Holder_of_boundary_expansions` glues these with interior harmonic estimates into the
`C^{1,α}` conclusion with explicit constants; `main_algebra` checks that they scale as claimed.
For the Dirichlet problem, `exists_harmonic_of_uniformExteriorSphere` provides `h`; the slack
`r < R` puts `D̄` inside `closure U` and the graph points of `ball x₀ r` on `frontier U`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §2.8 and Corollary 8.36.
* L. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995.
-/

open InnerProductSpace Metric Set Filter Topology
open scoped NNReal

@[expose] public noncomputable section

namespace BasicElliptic.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Oscillation on a compact set -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- On a compact set the oscillation bounds all differences. -/
theorem abs_sub_le_regionOsc_of_isCompact {w : E → ℝ} {D : Set E} (hD : IsCompact D)
    (hw : ContinuousOn w D) {y y' : E} (hy : y ∈ D) (hy' : y' ∈ D) :
    |w y - w y'| ≤ regionOsc w D := by
  have hc := hD.image_of_continuousOn hw
  rw [regionOsc_def, abs_le]
  have h1 := le_csSup hc.bddAbove (mem_image_of_mem w hy)
  have h2 := le_csSup hc.bddAbove (mem_image_of_mem w hy')
  have h3 := csInf_le hc.bddBelow (mem_image_of_mem w hy)
  have h4 := csInf_le hc.bddBelow (mem_image_of_mem w hy')
  constructor <;> linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- On a compact set the oscillation of a continuous function is nonnegative (it is `0` on the
empty set). -/
theorem regionOsc_nonneg_of_isCompact {w : E → ℝ} {D : Set E} (hD : IsCompact D)
    (hw : ContinuousOn w D) : 0 ≤ regionOsc w D := by
  rcases D.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · simp [h]
  · simpa using abs_sub_le_regionOsc_of_isCompact hD hw hp hp

/-! ### The constant and its algebra -/

/-- The constant of `harmonic_c1Holder_graph`, built from the gluing constant `C₀`, the
expansion constant `Ci` and radius fraction `c` of `exists_boundary_expansion`, and `K = 1 + L`:
`β + 72 C₀ K³ (Ci + c^{-(1+α)}) + 2 β (64 K / c)^α` with `β = 1 + Ci² + C₀ K (Ci + 1 / c)`. -/
def graphConst (α : ℝ≥0) (C₀ Ci c K : ℝ) : ℝ :=
  (1 + Ci ^ 2 + C₀ * K * (Ci + 1 / c)) +
    72 * C₀ * K ^ 3 * (Ci + 1 / c ^ (1 + (α : ℝ))) +
    2 * (1 + Ci ^ 2 + C₀ * K * (Ci + 1 / c)) * (64 * K / c) ^ (α : ℝ)

/-- **Scaling of the glued constants.** With `A r^{1+α} = Ci Q`, `r₀ = c r`,
`B' = Mg' + Ci A r^α + C₀ K (A r₀^α + O / r₀)` and `A' = C₀ K² (A + O / r₀^{1+α})` (the constants
of `c1Holder_of_boundary_expansions`), and `O + r Mg' ≤ Q`:
`r B' + r^{1+α} H ≤ graphConst α C₀ Ci c K * Q`, `H` the Hölder constant of `LinApproxOn`. -/
theorem main_algebra {α : ℝ≥0} {C₀ Ci c K r O Q Mg' A A' B' : ℝ}
    (hC₀ : 0 ≤ C₀) (hCi : 0 ≤ Ci) (hc0 : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K) (hr : 0 < r)
    (hO0 : 0 ≤ O) (hMg' : 0 ≤ Mg') (hQ : O + r * Mg' ≤ Q) (hA0 : 0 ≤ A)
    (hA : A * r ^ (1 + (α : ℝ)) = Ci * Q)
    (hB' : B' = Mg' + Ci * A * r ^ (α : ℝ) + C₀ * K * (A * (c * r) ^ (α : ℝ) + O / (c * r)))
    (hA' : A' = C₀ * K ^ 2 * (A + O / (c * r) ^ (1 + (α : ℝ)))) :
    r * B' + r ^ (1 + (α : ℝ)) * linApproxHolderConst α A' B' (c * r / (16 * K)) (1 / (4 * K))
      ≤ graphConst α C₀ Ci c K * Q := by
  set a : ℝ := (α : ℝ) with hadef
  have ha0 : 0 ≤ a := α.coe_nonneg
  have hrM : 0 ≤ r * Mg' := by positivity
  have hOQ : O ≤ Q := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hR : r ^ (1 + a) = r * r ^ a := by rw [Real.rpow_add hr, Real.rpow_one]
  have hR0 : 0 < r ^ (1 + a) := by positivity
  have hca : c ^ a ≤ 1 := Real.rpow_le_one hc0.le hc1 ha0
  have hc1a : (c * r) ^ (1 + a) = c ^ (1 + a) * r ^ (1 + a) := Real.mul_rpow hc0.le hr.le
  have hc1a0 : 0 < c ^ (1 + a) := Real.rpow_pos_of_pos hc0 _
  -- the bound on `r B'`
  have f1 : r * (Ci * A * r ^ a) = Ci ^ 2 * Q := by
    calc r * (Ci * A * r ^ a) = Ci * (A * (r * r ^ a)) := by ring
      _ = Ci ^ 2 * Q := by rw [← hR, hA]; ring
  have f2 : r * (A * (c * r) ^ a) ≤ Ci * Q := by
    have hCQ : 0 ≤ Ci * Q := by positivity
    calc r * (A * (c * r) ^ a) = c ^ a * (A * (r * r ^ a)) := by
          rw [Real.mul_rpow hc0.le hr.le]; ring
      _ = c ^ a * (Ci * Q) := by rw [← hR, hA]
      _ ≤ Ci * Q := mul_le_of_le_one_left hCQ hca
  have f3 : r * (O / (c * r)) ≤ Q / c := by
    rw [show r * (O / (c * r)) = O / c by field_simp]
    gcongr
  set β := 1 + Ci ^ 2 + C₀ * K * (Ci + 1 / c) with hβ
  have hCK : 0 ≤ C₀ * K := by positivity
  have hrB : r * B' ≤ β * Q := by
    have e1 : r * B' = r * Mg' + r * (Ci * A * r ^ a) +
        C₀ * K * (r * (A * (c * r) ^ a) + r * (O / (c * r))) := by rw [hB']; ring
    have e2 : β * Q = Q + Ci ^ 2 * Q + C₀ * K * (Ci * Q + Q / c) := by rw [hβ]; ring
    have e3 : C₀ * K * (r * (A * (c * r) ^ a) + r * (O / (c * r))) ≤
        C₀ * K * (Ci * Q + Q / c) := by gcongr
    rw [e1, e2, f1]
    linarith
  have hB'0 : 0 ≤ B' := by rw [hB']; positivity
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  -- the Hölder constant
  set x := 18 / (1 / (4 * K)) * A' with hx
  set y := 2 * B' * (4 / (c * r / (16 * K))) ^ a with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hH : linApproxHolderConst α A' B' (c * r / (16 * K)) (1 / (4 * K)) ≤ x + y :=
    max_le (by linarith) (by linarith)
  have hRx : r ^ (1 + a) * x ≤ 72 * C₀ * K ^ 3 * (Ci * Q + Q / c ^ (1 + a)) := by
    have e1 : r ^ (1 + a) * x =
        72 * C₀ * K ^ 3 * (A * r ^ (1 + a) + O / c ^ (1 + a)) := by
      rw [hx, hA', hc1a]; field_simp; ring
    rw [e1, hA]
    gcongr
  have hRy : r ^ (1 + a) * y ≤ 2 * (β * Q) * (64 * K / c) ^ a := by
    have h4 : r * (4 / (c * r / (16 * K))) = 64 * K / c := by field_simp; ring
    have h5 : r ^ a * (4 / (c * r / (16 * K))) ^ a = (64 * K / c) ^ a := by
      rw [← Real.mul_rpow hr.le (by positivity), h4]
    have e1 : r ^ (1 + a) * y = 2 * (r * B') * (64 * K / c) ^ a := by
      rw [hy, hR, ← h5]; ring
    rw [e1]
    gcongr
  have hfin : graphConst α C₀ Ci c K * Q = β * Q +
      72 * C₀ * K ^ 3 * (Ci * Q + Q / c ^ (1 + a)) + 2 * (β * Q) * (64 * K / c) ^ a := by
    rw [graphConst, ← hadef, ← hβ]; ring
  rw [hfin]
  have := mul_le_mul_of_nonneg_left hH hR0.le
  rw [mul_add] at this
  linarith

/-! ### The main estimate -/

/-- **Boundary `C^{1,α}` regularity and estimate for harmonic functions above a `C^{1,α}`
graph** (GT Cor. 8.36 shape, continuous solutions). There is `C = C(E, α, K, L)` such that if
`u` is continuous on `closure (supergraph e f) ∩ closedBall x₀ r`, harmonic in
`supergraph e f ∩ ball x₀ r` and equal to `g` on the graph, then on
`S = closure (supergraph e f) ∩ closedBall x₀ (r / 2)` the within-`T` derivative
(`T = closure (supergraph e f) ∩ ball x₀ r`) is a derivative, is continuous and `α`-Hölder, and
`r ‖Du‖ + r^{1+α} [Du]_α ≤ C (osc u + r Mg' + r^{1+α} Mg)`. -/
theorem harmonic_c1Holder_graph (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) (K L : ℝ) (hK : 0 ≤ K)
    (hL : 0 ≤ L) :
    ∃ C : ℝ, ∀ (e x₀ : E) (r : ℝ) (f g u : E → ℝ) (Mf Mg : ℝ≥0) (Mg' : ℝ),
      ‖e‖ = 1 → 0 < r → Differentiable ℝ f → HolderWith Mf α (fderiv ℝ f) →
      (∀ y, ‖fderiv ℝ f y‖ ≤ L) → (Mf : ℝ) * r ^ (α : ℝ) ≤ K →
      Differentiable ℝ g → HolderWith Mg α (fderiv ℝ g) →
      (∀ y ∈ closedBall x₀ r, ‖fderiv ℝ g y‖ ≤ Mg') →
      ContinuousOn u (closure (supergraph e f) ∩ closedBall x₀ r) →
      HarmonicOnNhd u (supergraph e f ∩ ball x₀ r) →
      (∀ y ∈ graph e f ∩ ball x₀ r, u y = g y) →
      let S := closure (supergraph e f) ∩ closedBall x₀ (r / 2)
      let T := closure (supergraph e f) ∩ ball x₀ r
      (∀ p ∈ S, HasFDerivWithinAt u (fderivWithin ℝ u T p) T p) ∧
      ContinuousOn (fderivWithin ℝ u T) S ∧
      (∃ H : ℝ≥0, HolderOnWith H α (fderivWithin ℝ u T) S) ∧
      ∀ p ∈ S, r * ‖fderivWithin ℝ u T p‖ +
          r ^ (1 + (α : ℝ)) * holderSeminormOn α (fderivWithin ℝ u T) S ≤
        C * (regionOsc u (closure (supergraph e f) ∩ closedBall x₀ r) + r * Mg' +
          r ^ (1 + (α : ℝ)) * Mg) := by
  obtain ⟨c, hc0, hc8, Ci, hCi, hexp⟩ := exists_boundary_expansion (E := E) α hα0 hα1 K hK
  refine ⟨graphConst α (glueConst E) Ci c (1 + L), ?_⟩
  intro e x₀ r f g u Mf Mg Mg' he hr hf hHf hfL hMfK hg hHg hDg hu hharm hug S T
  have hDc : IsCompact (closure (supergraph e f) ∩ closedBall x₀ r) :=
    (isCompact_closedBall x₀ r).inter_left isClosed_closure
  set O := regionOsc u (closure (supergraph e f) ∩ closedBall x₀ r) with hOdef
  have hO : ∀ z ∈ T, ∀ w ∈ T, |u z - u w| ≤ O := fun z hz w hw ↦
    abs_sub_le_regionOsc_of_isCompact hDc hu ⟨hz.1, ball_subset_closedBall hz.2⟩
      ⟨hw.1, ball_subset_closedBall hw.2⟩
  have hO0 : 0 ≤ O := regionOsc_nonneg_of_isCompact hDc hu
  have hMg' : 0 ≤ Mg' := (norm_nonneg _).trans (hDg x₀ (mem_closedBall_self hr.le))
  set Q := O + r * Mg' + r ^ (1 + (α : ℝ)) * Mg with hQdef
  set A := Ci * Q / r ^ (1 + (α : ℝ)) with hAdef
  have hexp' : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4), ∃ Λ : E →L[ℝ] ℝ,
      ‖Λ - fderiv ℝ g y‖ ≤ Ci * A * r ^ (α : ℝ) ∧
      ∀ z ∈ closure (supergraph e f) ∩ ball y (c * r),
        |u z - u y - Λ (z - y)| ≤ A * ‖z - y‖ ^ (1 + (α : ℝ)) :=
    hexp e x₀ r f g u Mf Mg Mg' O he hr hf hHf hMfK hg hHg hDg hO0 hu hharm hug hO
  choose! Λb hΛb using hexp'
  have hR0 : 0 < r ^ (1 + (α : ℝ)) := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hr₀r : c * r ≤ r / 8 := by nlinarith
  have hslope : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4),
      ‖Λb y‖ ≤ Mg' + Ci * A * r ^ (α : ℝ) := by
    intro y hy
    have h1 := (hΛb y hy).1
    have h2 := hDg y (closedBall_subset_closedBall (by linarith) hy.2)
    have h3 := norm_sub_norm_le (Λb y) (fderiv ℝ g y)
    linarith
  have hB : 0 ≤ Mg' + Ci * A * r ^ (α : ℝ) := by positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := c1Holder_of_boundary_expansions he hf hfL hharm hα0
    hα1.le hA0 (mul_pos hc0 hr) hr₀r hO0 hO (fun y hy ↦ (hΛb y hy).2) hslope hB
  refine ⟨fun p hp ↦ by rw [h2 hp]; exact h1 p hp, h5, ⟨_, h3⟩, fun p hp ↦ ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left (h6 p hp) hr.le)
    (mul_le_mul_of_nonneg_left h4 hR0.le)).trans ?_
  have hAeq : A * r ^ (1 + (α : ℝ)) = Ci * Q := by rw [hAdef]; field_simp
  have hOQ : O + r * Mg' ≤ Q := by
    have : 0 ≤ r ^ (1 + (α : ℝ)) * Mg := by positivity
    rw [hQdef]; linarith
  exact main_algebra (glueConst_nonneg E) hCi hc0 (by linarith) (by linarith) hr hO0
    hMg' hOQ hA0 hAeq (by ring) rfl

/-! ### The Dirichlet problem -/

/-- **Dirichlet problem with `C^{1,α}` regularity at graph portions of the boundary.** There is
`C = C(E, α, K, L)` such that: if `U` is bounded, open, with a uniform exterior sphere, and `g` is
Lipschitz on `closure U`, then there is `h`, continuous on `closure U`, harmonic in `U`, with
`h = g` on `frontier U`, which at every graph portion `U ∩ ball x₀ R = supergraph e f ∩ ball x₀ R`
(`r < R`) where `g` has `α`-Hölder derivative satisfies the conclusion of
`harmonic_c1Holder_graph` on `ball x₀ r`. -/
theorem harmonic_dirichlet_graph (α : ℝ≥0) (hα0 : 0 < α) (hα1 : α < 1) (K L : ℝ) (hK : 0 ≤ K)
    (hL : 0 ≤ L) :
    ∃ C : ℝ, ∀ (U : Set E) (g : E → ℝ) (Kg : ℝ≥0), IsOpen U → Bornology.IsBounded U →
      UniformExteriorSphereOn U → LipschitzOnWith Kg g (closure U) →
      ∃ h : E → ℝ, ContinuousOn h (closure U) ∧ HarmonicOnNhd h U ∧
        (∀ x ∈ frontier U, h x = g x) ∧
        ∀ (e x₀ : E) (r R : ℝ) (f : E → ℝ) (Mf Mg : ℝ≥0) (Mg' : ℝ),
          r < R → U ∩ ball x₀ R = supergraph e f ∩ ball x₀ R →
          ‖e‖ = 1 → 0 < r → Differentiable ℝ f → HolderWith Mf α (fderiv ℝ f) →
          (∀ y, ‖fderiv ℝ f y‖ ≤ L) → (Mf : ℝ) * r ^ (α : ℝ) ≤ K →
          Differentiable ℝ g → HolderWith Mg α (fderiv ℝ g) →
          (∀ y ∈ closedBall x₀ r, ‖fderiv ℝ g y‖ ≤ Mg') →
          let S := closure (supergraph e f) ∩ closedBall x₀ (r / 2)
          let T := closure (supergraph e f) ∩ ball x₀ r
          (∀ p ∈ S, HasFDerivWithinAt h (fderivWithin ℝ h T p) T p) ∧
          ContinuousOn (fderivWithin ℝ h T) S ∧
          (∃ H : ℝ≥0, HolderOnWith H α (fderivWithin ℝ h T) S) ∧
          ∀ p ∈ S, r * ‖fderivWithin ℝ h T p‖ +
              r ^ (1 + (α : ℝ)) * holderSeminormOn α (fderivWithin ℝ h T) S ≤
            C * (regionOsc h (closure (supergraph e f) ∩ closedBall x₀ r) + r * Mg' +
              r ^ (1 + (α : ℝ)) * Mg) := by
  obtain ⟨C, hC⟩ := harmonic_c1Holder_graph (E := E) α hα0 hα1 K L hK hL
  refine ⟨C, fun U g Kg hU hUb hext hg ↦ ?_⟩
  obtain ⟨h, hc, hh, hb⟩ := exists_harmonic_of_uniformExteriorSphere hU hUb hext hg
  refine ⟨h, hc, hh, hb, ?_⟩
  intro e x₀ r R f Mf Mg Mg' hrR hUR he hr hf hHf hfL hMfK hg' hHg hDg
  have hsub : ball x₀ R ∩ supergraph e f ⊆ U := by
    rw [inter_comm, ← hUR]; exact inter_subset_left
  -- closed supergraph points of `closedBall x₀ r` lie in `closure U`
  have hcl : ∀ x ∈ closure (supergraph e f), x ∈ ball x₀ R → x ∈ closure U := fun x hx hxR ↦
    closure_mono hsub (isOpen_ball.inter_closure ⟨hxR, hx⟩)
  have hcont : ContinuousOn h (closure (supergraph e f) ∩ closedBall x₀ r) :=
    hc.mono fun x hx ↦ hcl x hx.1 (closedBall_subset_ball hrR hx.2)
  have hharm : HarmonicOnNhd h (supergraph e f ∩ ball x₀ r) := fun x hx ↦ by
    have hx' : x ∈ supergraph e f ∩ ball x₀ R := ⟨hx.1, ball_subset_ball hrR.le hx.2⟩
    rw [← hUR] at hx'
    exact hh x hx'.1
  have hbd : ∀ y ∈ graph e f ∩ ball x₀ r, h y = g y := by
    intro y hy
    have hyR : y ∈ ball x₀ R := ball_subset_ball hrR.le hy.2
    refine hb y ?_
    rw [hU.frontier_eq]
    refine ⟨hcl y ((mem_closure_supergraph_iff he hf.continuous).2 hy.1.ge) hyR, fun hyU ↦ ?_⟩
    have hy' : y ∈ U ∩ ball x₀ R := ⟨hyU, hyR⟩
    rw [hUR] at hy'
    have h0 : height e f y = 0 := hy.1
    have h1 : 0 < height e f y := hy'.1
    linarith
  exact hC e x₀ r f g h Mf Mg Mg' he hr hf hHf hfL hMfK hg' hHg hDg hcont hharm hbd

end BasicElliptic.Graph
