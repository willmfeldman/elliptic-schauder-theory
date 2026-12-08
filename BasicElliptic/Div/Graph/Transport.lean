/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Div.Graph.Flatten
public import BasicElliptic.Div.Dirichlet.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Transport of graph Dirichlet solutions to half balls

Let `e` be a unit vector, `γ` a `C¹` function with `‖Dγ‖ ≤ L`, `Φ = unflatten e γ`,
`Ψ = flatten e γ` and `J z = flattenDeriv e γ z` (the derivative of `Ψ` at `Φ z`, since `J`
depends only on `proj e z`). Write `T = closure (supergraph e γ) ∩ ball x r` and
`H = halfBall e y s` with `Φ (closedBall y s) ⊆ ball x r`.

* `BasicElliptic.Div.IsGraphDirichletSolOn.comp_unflatten`: if `w` is a Dirichlet solution on `T`
  with data `a, G, f, g`, then `v = w ∘ Φ` is a Dirichlet solution on `H` with data
  `flatCoeff e γ a = J (a ∘ Φ) J†`, `flatField e γ G = J (G ∘ Φ)`, `f ∘ Φ`, `g ∘ Φ`.
* Bounds for the transported data on `H`: `isUniformlyElliptic_flatCoeff`
  (`lam / (1 + L)²`, `Λ (1 + L)²`), `holderOnWith_flatCoeff`
  (`(1 + L)² (1 + L)^α Ka + 2 (1 + L) Λ Mγ`), `holderOnWith_flatField`
  (`(1 + L) (1 + L)^α KG + Mγ MG`), `norm_flatField_le` (`(1 + L) MG`),
  `aestronglyMeasurable_comp_unflatten`, and for the boundary datum
  `fderivWithin_comp_unflatten`, `holderOnWith_fderivWithin_comp_unflatten`
  (`(1 + L) (1 + L)^α Kg + Mg Mγ`), `norm_fderivWithin_comp_unflatten_le` (`(1 + L) Mg`).
* `BasicElliptic.Div.fderivWithin_eq_comp_flatten`: gradient back-transport. For `p ∈ T` with
  `Ψ p ∈ ball y s`, `D_T w(p) = D_H v(Ψ p) ∘ DΨ(p)`.
* `BasicElliptic.Div.regionOsc_comp_unflatten_le`: `osc_H v ≤ osc_T w`.

## Proof

A test `χ ∈ C¹_c(ball y s)` vanishing on `flatPart e` gives `φ = χ ∘ Ψ ∈ C¹_c(ball x r)`
vanishing on the graph, with `∇φ(p) = DΨ(p)† ∇χ(Ψ p)`. On `T \ Φ(H)` the point `Ψ p` lies in
`halfSpace e` but not in `closedBall y s ⊇ tsupport χ`, so all three integrands of the weak
identity vanish there and the integrals over `T` are integrals over `Φ(H)`; the measure-preserving
change of variables `Graph.setIntegral_image_unflatten` turns them into integrals over `H`
(no integrability is needed). Pointwise, `∇_H v(z) = DΦ(z)† ∇_T w(Φ z)` and `J(z) DΦ(z) = 1`,
which gives `⟪ã ∇v, ∇χ⟫ = ⟪a ∇w, ∇φ⟫ ∘ Φ` and `⟪G̃, ∇χ⟫ = ⟪G, ∇φ⟫ ∘ Φ`. The bounds are triangle
inequalities for products, with `‖J‖, ‖DΦ‖ ≤ 1 + L`, `[J]_α, [DΦ]_α ≤ Mγ` and `Φ`
`(1 + L)`-Lipschitz. The back-transport is the chain rule for `w = v ∘ Ψ` on the relative
neighbourhood `T ∩ Ψ⁻¹(ball y s) ⊆ Φ(H)` of `p`, with unique differentiability of `T`
(`Graph.uniqueDiffWithinAt_closure_supergraph_inter`).

## References

* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001, §6.2, §8.11.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set RealInnerProductSpace ContinuousLinearMap
open scoped Gradient NNReal

namespace BasicElliptic.Div

open Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {e : E} {γ : E → ℝ}

/-! ### The transported data -/

/-- The flattened coefficient `ã z = J z ∘ a (Φ z) ∘ (J z)†`, with `J z = flattenDeriv e γ z`
(the derivative of `flatten e γ` at `unflatten e γ z`) and `Φ = unflatten e γ`. -/
def flatCoeff (e : E) (γ : E → ℝ) (a : E → E →L[ℝ] E) (z : E) : E →L[ℝ] E :=
  flattenDeriv e γ z ∘L a (unflatten e γ z) ∘L adjoint (flattenDeriv e γ z)

/-- The flattened field `G̃ z = J z (G (Φ z))`, with `J z = flattenDeriv e γ z`. -/
def flatField (e : E) (γ : E → ℝ) (G : E → E) (z : E) : E :=
  flattenDeriv e γ z (G (unflatten e γ z))

/-! ### Chain rules -/

private theorem toDual_adjoint (A : E →L[ℝ] E) (g : E) :
    InnerProductSpace.toDual ℝ E (adjoint A g) = (InnerProductSpace.toDual ℝ E g).comp A := by
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, coe_comp, Function.comp_apply]
  exact adjoint_inner_left _ _ _

/-- Chain rule: `∇(χ ∘ Ψ)(p) = DΨ(p)† ∇χ(Ψ p)`. -/
theorem gradient_comp_flatten (hγ : Differentiable ℝ γ) {χ : E → ℝ} {p : E}
    (hχ : DifferentiableAt ℝ χ (flatten e γ p)) :
    ∇ (fun q ↦ χ (flatten e γ q)) p = adjoint (flattenDeriv e γ p) (∇ χ (flatten e γ p)) := by
  have h : HasFDerivAt (fun q ↦ χ (flatten e γ q))
      (InnerProductSpace.toDual ℝ E (adjoint (flattenDeriv e γ p) (∇ χ (flatten e γ p)))) p := by
    rw [toDual_adjoint]
    exact hχ.hasGradientAt.hasFDerivAt.comp p (hasFDerivAt_flatten hγ p)
  rw [gradient, h.fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- Chain rule within sets: `∇_s (w ∘ Φ)(z) = DΦ(z)† ∇_t w(Φ z)` when `Φ` maps `s` into `t`. -/
theorem gradientWithin_comp_unflatten (hγ : Differentiable ℝ γ) {w : E → ℝ} {s t : Set E}
    {z : E} (hw : DifferentiableWithinAt ℝ w t (unflatten e γ z))
    (hst : MapsTo (unflatten e γ) s t) (hs : UniqueDiffWithinAt ℝ s z) :
    gradientWithin (fun z ↦ w (unflatten e γ z)) s z =
      adjoint (unflattenDeriv e γ z) (gradientWithin w t (unflatten e γ z)) := by
  have h : HasFDerivWithinAt (fun z ↦ w (unflatten e γ z))
      (InnerProductSpace.toDual ℝ E
        (adjoint (unflattenDeriv e γ z) (gradientWithin w t (unflatten e γ z)))) s z := by
    rw [toDual_adjoint]
    exact hw.hasGradientWithinAt.hasFDerivWithinAt.comp z
      (hasFDerivAt_unflatten hγ z).hasFDerivWithinAt hst
  rw [gradientWithin, h.fderivWithin hs, LinearIsometryEquiv.symm_apply_apply]

omit [FiniteDimensional ℝ E] in
/-- Chain rule for a globally differentiable function:
`D_s (g ∘ Φ)(z) = Dg(Φ z) ∘ DΦ(z)`. -/
theorem fderivWithin_comp_unflatten (hγ : Differentiable ℝ γ) {g : E → ℝ} {s : Set E} {z : E}
    (hg : DifferentiableAt ℝ g (unflatten e γ z)) (hs : UniqueDiffWithinAt ℝ s z) :
    fderivWithin ℝ (fun z ↦ g (unflatten e γ z)) s z =
      fderiv ℝ g (unflatten e γ z) ∘L unflattenDeriv e γ z :=
  (hg.hasFDerivAt.comp z (hasFDerivAt_unflatten hγ z)).hasFDerivWithinAt.fderivWithin hs

/-! ### Sets -/

omit [FiniteDimensional ℝ E] in
/-- `Φ` maps `halfBall e y s` into `T = closure (supergraph e γ) ∩ ball x r` when
`Φ (closedBall y s) ⊆ ball x r`. -/
theorem mapsTo_unflatten_halfBall (he : ‖e‖ = 1) (hγ : Continuous γ) {x y : E} {r s : ℝ}
    (hsub : unflatten e γ '' closedBall y s ⊆ ball x r) :
    MapsTo (unflatten e γ) (halfBall e y s) (closure (supergraph e γ) ∩ ball x r) :=
  fun z hz ↦ ⟨by rw [← image_unflatten_halfSpace he hγ]; exact mem_image_of_mem _ hz.2,
    hsub (mem_image_of_mem _ hz.1)⟩

omit [FiniteDimensional ℝ E] in
/-- Points of `closure (supergraph e γ)` flatten into `halfSpace e`. -/
theorem flatten_mem_halfSpace (he : ‖e‖ = 1) (hγ : Continuous γ) {p : E}
    (hp : p ∈ closure (supergraph e γ)) : flatten e γ p ∈ halfSpace e := by
  rw [← preimage_flatten_halfSpace_eq_closure he hγ] at hp
  exact hp

private theorem inner_flatCoeff_apply (he : ‖e‖ = 1) (A : E →L[ℝ] E) (z v c : E) :
    ⟪(flattenDeriv e γ z ∘L A ∘L adjoint (flattenDeriv e γ z))
        (adjoint (unflattenDeriv e γ z) v), c⟫ = ⟪A v, adjoint (flattenDeriv e γ z) c⟫ := by
  have h : adjoint (flattenDeriv e γ z) (adjoint (unflattenDeriv e γ z) v) = v := by
    rw [← comp_apply, ← adjoint_comp, unflattenDeriv_comp_flattenDeriv he rfl, adjoint_id,
      ContinuousLinearMap.id_apply]
  simp only [coe_comp, Function.comp_apply, h]
  exact (adjoint_inner_right _ _ _).symm

/-! ### Gradient back-transport -/

omit [FiniteDimensional ℝ E] in
/-- **Gradient back-transport.** For `p ∈ T = closure (supergraph e γ) ∩ ball x r` with
`flatten e γ p ∈ ball y s`, the derivative of `w` within `T` at `p` is the derivative of
`w ∘ unflatten e γ` within `halfBall e y s` at `flatten e γ p`, composed with
`flattenDeriv e γ p`. -/
theorem fderivWithin_eq_comp_flatten {L : ℝ} {w : E → ℝ} {x y : E} {r s : ℝ} (he : ‖e‖ = 1)
    (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L)
    (hw : DifferentiableOn ℝ w (closure (supergraph e γ) ∩ ball x r))
    (hsub : unflatten e γ '' closedBall y s ⊆ ball x r) {p : E}
    (hp : p ∈ closure (supergraph e γ) ∩ ball x r) (hpy : flatten e γ p ∈ ball y s) :
    fderivWithin ℝ w (closure (supergraph e γ) ∩ ball x r) p =
      fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) (halfBall e y s) (flatten e γ p) ∘L
        flattenDeriv e γ p := by
  have hmaps := mapsTo_unflatten_halfBall he hγ.continuous hsub
  have hNn : flatten e γ ⁻¹' ball y s ∈ nhds p :=
    (continuous_flatten hγ.continuous).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hpy)
  have hTN : MapsTo (flatten e γ) (closure (supergraph e γ) ∩ ball x r ∩ flatten e γ ⁻¹' ball y s)
      (halfBall e y s) :=
    fun q hq ↦ ⟨ball_subset_closedBall hq.2, flatten_mem_halfSpace he hγ.continuous hq.1.1⟩
  have hpH : flatten e γ p ∈ halfBall e y s := hTN ⟨hp, hpy⟩
  have hwp : DifferentiableWithinAt ℝ w (closure (supergraph e γ) ∩ ball x r)
      (unflatten e γ (flatten e γ p)) := by
    rw [unflatten_flatten he]; exact hw p hp
  have hv : DifferentiableWithinAt ℝ (fun z ↦ w (unflatten e γ z)) (halfBall e y s)
      (flatten e γ p) :=
    hwp.comp (flatten e γ p) (differentiable_unflatten hγ _).differentiableWithinAt hmaps
  have hcomp := hv.hasFDerivWithinAt.comp p (hasFDerivAt_flatten hγ p).hasFDerivWithinAt hTN
  have hfun : (fun z ↦ w (unflatten e γ z)) ∘ flatten e γ = w :=
    funext fun q ↦ by simp [unflatten_flatten he]
  rw [hfun, hasFDerivWithinAt_inter hNn] at hcomp
  exact hcomp.fderivWithin
    (uniqueDiffWithinAt_closure_supergraph_inter he hγ hL isOpen_ball hp)

omit [FiniteDimensional ℝ E] in
/-- The oscillation of `w ∘ unflatten e γ` on `halfBall e y s` is at most that of `w` on `T`,
for `w` bounded on `T` and a nonempty half ball. -/
theorem regionOsc_comp_unflatten_le {w : E → ℝ} {x y : E} {r s : ℝ} (he : ‖e‖ = 1)
    (hγ : Continuous γ) (hsub : unflatten e γ '' closedBall y s ⊆ ball x r)
    (hne : (halfBall e y s).Nonempty)
    (hbdd : BddAbove (w '' (closure (supergraph e γ) ∩ ball x r)))
    (hbdd' : BddBelow (w '' (closure (supergraph e γ) ∩ ball x r))) :
    regionOsc (fun z ↦ w (unflatten e γ z)) (halfBall e y s) ≤
      regionOsc w (closure (supergraph e γ) ∩ ball x r) := by
  have hsubset : (fun z ↦ w (unflatten e γ z)) '' halfBall e y s ⊆
      w '' (closure (supergraph e γ) ∩ ball x r) := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem w (mapsTo_unflatten_halfBall he hγ hsub hz)
  have hne' := hne.image (fun z ↦ w (unflatten e γ z))
  simp only [regionOsc_def]
  linarith [csSup_le_csSup hbdd hne' hsubset, csInf_le_csInf hbdd' hne' hsubset]

/-! ### Bounds for the transported data -/

section Bounds

variable {L : ℝ} {Mγ α : ℝ≥0}

omit [FiniteDimensional ℝ E] in
private theorem one_add_pos (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) : 0 < 1 + L := by
  linarith [(norm_nonneg _).trans (hL 0)]

omit [FiniteDimensional ℝ E] in
private theorem norm_comp_sub_comp_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A A' : E →L[ℝ] F) (B B' : E →L[ℝ] E) :
    ‖A ∘L B - A' ∘L B'‖ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ := by
  have h : A ∘L B - A' ∘L B' = (A - A') ∘L B + A' ∘L (B - B') := by
    rw [sub_comp, comp_sub]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _))

omit [FiniteDimensional ℝ E] in
private theorem norm_apply_sub_apply_le (A A' : E →L[ℝ] E) (u u' : E) :
    ‖A u - A' u'‖ ≤ ‖A - A'‖ * ‖u‖ + ‖A'‖ * ‖u - u'‖ := by
  have h : A u - A' u' = (A - A') u + A' (u - u') := by
    simp only [sub_apply, map_sub]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (le_opNorm _ _) (le_opNorm _ _))

omit [FiniteDimensional ℝ E] in
/-- A Hölder bound on `t` transported along `Φ = unflatten e γ` (which is `(1 + L)`-Lipschitz):
`‖h (Φ z) - h (Φ z')‖ ≤ K (1 + L)^α ‖z - z'‖^α` for `z, z' ∈ s`, `Φ s ⊆ t`. -/
theorem norm_sub_comp_unflatten_le {F : Type*} [SeminormedAddCommGroup F] {K : ℝ≥0}
    {h : E → F} {s t : Set E} (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) (hh : HolderOnWith K α h t)
    (hst : MapsTo (unflatten e γ) s t) {z z' : E} (hz : z ∈ s) (hz' : z' ∈ s) :
    ‖h (unflatten e γ z) - h (unflatten e γ z')‖ ≤
      K * (1 + L) ^ (α : ℝ) * ‖z - z'‖ ^ (α : ℝ) := by
  rw [← dist_eq_norm]
  refine (hh.dist_le (hst hz) (hst hz')).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (one_add_pos hL).le (norm_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ K.coe_nonneg
  rw [dist_eq_norm]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_unflatten_sub_le he hγ hL z z') α.coe_nonneg

/-- **Ellipticity of the flattened coefficient**: `lam / (1 + L)²` and `Λ (1 + L)²`. -/
theorem isUniformlyElliptic_flatCoeff {lam Λ : ℝ} {a : E → E →L[ℝ] E} {s t : Set E}
    (he : ‖e‖ = 1) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) (hlam : 0 ≤ lam)
    (ha : IsUniformlyElliptic lam Λ a t) (hst : MapsTo (unflatten e γ) s t) :
    IsUniformlyElliptic (lam / (1 + L) ^ 2) (Λ * (1 + L) ^ 2) (flatCoeff e γ a) s := by
  have hL1 := one_add_pos hL
  intro z hz
  obtain ⟨hlow, hup⟩ := ha _ (hst hz)
  set J := flattenDeriv e γ z
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · have hξ : ‖ξ‖ ≤ (1 + L) * ‖adjoint J ξ‖ := by
      have h1 : adjoint (unflattenDeriv e γ z) (adjoint J ξ) = ξ := by
        rw [← comp_apply, ← adjoint_comp, flattenDeriv_comp_unflattenDeriv he rfl, adjoint_id,
          ContinuousLinearMap.id_apply]
      calc ‖ξ‖ = ‖adjoint (unflattenDeriv e γ z) (adjoint J ξ)‖ := by rw [h1]
        _ ≤ ‖adjoint (unflattenDeriv e γ z)‖ * ‖adjoint J ξ‖ := le_opNorm _ _
        _ ≤ (1 + L) * ‖adjoint J ξ‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (norm_unflattenDeriv_le he hL z) (norm_nonneg _)
    have hinner : ⟪flatCoeff e γ a z ξ, ξ⟫ =
        ⟪a (unflatten e γ z) (adjoint J ξ), adjoint J ξ⟫ := by
      simp only [flatCoeff, coe_comp, Function.comp_apply, J]
      exact (adjoint_inner_right _ _ _).symm
    rw [hinner]
    refine le_trans ?_ (hlow _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hL1 2)]
    calc lam * ‖ξ‖ ^ 2 ≤ lam * ((1 + L) * ‖adjoint J ξ‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ 2) hlam
      _ = lam * ‖adjoint J ξ‖ ^ 2 * (1 + L) ^ 2 := by ring
  · have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hup
    have hJ : ‖J‖ ≤ 1 + L := norm_flattenDeriv_le he hL z
    calc ‖flatCoeff e γ a z‖ ≤ ‖J‖ * (‖a (unflatten e γ z)‖ * ‖adjoint J‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (1 + L) * (Λ * (1 + L)) := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul hJ (mul_le_mul hup hJ (norm_nonneg _) hΛ) (by positivity) hL1.le
      _ = Λ * (1 + L) ^ 2 := by ring

/-- **Hölder bound for the flattened coefficient**, pointwise form:
`‖ã z - ã z'‖ ≤ ((1 + L)² (1 + L)^α Ka + 2 (1 + L) Λ Mγ) ‖z - z'‖^α`. -/
theorem norm_flatCoeff_sub_le {Λ : ℝ} {Ka : ℝ≥0} {a : E → E →L[ℝ] E} {s t : Set E}
    (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L)
    (hH : HolderWith Mγ α (fderiv ℝ γ)) (ha : HolderOnWith Ka α a t)
    (haΛ : ∀ p ∈ t, ‖a p‖ ≤ Λ) (hst : MapsTo (unflatten e γ) s t) {z z' : E} (hz : z ∈ s)
    (hz' : z' ∈ s) :
    ‖flatCoeff e γ a z - flatCoeff e γ a z'‖ ≤
      ((1 + L) ^ 2 * (1 + L) ^ (α : ℝ) * Ka + 2 * (1 + L) * Λ * Mγ) *
        ‖z - z'‖ ^ (α : ℝ) := by
  have hL1 := one_add_pos hL
  have hLa : 0 ≤ (1 + L) ^ (α : ℝ) := Real.rpow_nonneg hL1.le _
  set d := ‖z - z'‖ ^ (α : ℝ)
  have hd : 0 ≤ d := Real.rpow_nonneg (norm_nonneg _) _
  set J := flattenDeriv e γ z
  set J' := flattenDeriv e γ z'
  set A := a (unflatten e γ z)
  set A' := a (unflatten e γ z')
  have hJ : ‖J‖ ≤ 1 + L := norm_flattenDeriv_le he hL z
  have hJ' : ‖J'‖ ≤ 1 + L := norm_flattenDeriv_le he hL z'
  have hJJ : ‖J - J'‖ ≤ Mγ * d := norm_flattenDeriv_sub_le he hH z z'
  have hJJ' : ‖adjoint J - adjoint J'‖ ≤ Mγ * d := by
    rw [← map_sub, LinearIsometryEquiv.norm_map]; exact hJJ
  have hA : ‖A‖ ≤ Λ := haΛ _ (hst hz)
  have hA' : ‖A'‖ ≤ Λ := haΛ _ (hst hz')
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hA
  have hAA : ‖A - A'‖ ≤ Ka * (1 + L) ^ (α : ℝ) * d :=
    norm_sub_comp_unflatten_le he hγ hL ha hst hz hz'
  have hB : ‖A ∘L adjoint J‖ ≤ Λ * (1 + L) := (opNorm_comp_le _ _).trans (by
    rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul hA hJ (norm_nonneg _) hΛ)
  have hBB : ‖A ∘L adjoint J - A' ∘L adjoint J'‖ ≤
      Ka * (1 + L) ^ (α : ℝ) * d * (1 + L) + Λ * (Mγ * d) := by
    refine (norm_comp_sub_comp_le _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul hAA hJ (norm_nonneg _) (mul_nonneg (mul_nonneg Ka.coe_nonneg hLa) hd)
    · exact mul_le_mul hA' hJJ' (norm_nonneg _) hΛ
  calc ‖flatCoeff e γ a z - flatCoeff e γ a z'‖ =
        ‖J ∘L (A ∘L adjoint J) - J' ∘L (A' ∘L adjoint J')‖ := rfl
    _ ≤ ‖J - J'‖ * ‖A ∘L adjoint J‖ + ‖J'‖ * ‖A ∘L adjoint J - A' ∘L adjoint J'‖ :=
        norm_comp_sub_comp_le _ _ _ _
    _ ≤ Mγ * d * (Λ * (1 + L)) +
          (1 + L) * (Ka * (1 + L) ^ (α : ℝ) * d * (1 + L) + Λ * (Mγ * d)) :=
        add_le_add (mul_le_mul hJJ hB (norm_nonneg _) (mul_nonneg Mγ.coe_nonneg hd))
          (mul_le_mul hJ' hBB (norm_nonneg _) hL1.le)
    _ = _ := by ring

/-- **Hölder bound for the flattened coefficient**:
`[ã]_α ≤ (1 + L)² (1 + L)^α Ka + 2 (1 + L) Λ Mγ` on `s` when `Φ s ⊆ t`. -/
theorem holderOnWith_flatCoeff {Λ : ℝ} {Ka : ℝ≥0} {a : E → E →L[ℝ] E} {s t : Set E}
    (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L)
    (hH : HolderWith Mγ α (fderiv ℝ γ)) (ha : HolderOnWith Ka α a t)
    (haΛ : ∀ p ∈ t, ‖a p‖ ≤ Λ) (hΛ : 0 ≤ Λ) (hst : MapsTo (unflatten e γ) s t) :
    HolderOnWith (Real.toNNReal ((1 + L) ^ 2 * (1 + L) ^ (α : ℝ) * Ka + 2 * (1 + L) * Λ * Mγ))
      α (flatCoeff e γ a) s := by
  have hL1 := one_add_pos hL
  have hLa : 0 ≤ (1 + L) ^ (α : ℝ) := Real.rpow_nonneg hL1.le _
  refine holderOnWith_of_dist_le (add_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) hLa) Ka.coe_nonneg)
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL1.le) hΛ) Mγ.coe_nonneg))
    fun z hz z' hz' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_flatCoeff_sub_le he hγ hL hH ha haΛ hst hz hz'

omit [FiniteDimensional ℝ E] in
/-- Sup bound for the flattened field: `‖G̃‖ ≤ (1 + L) MG`. -/
theorem norm_flatField_le {MG : ℝ} {G : E → E} {s t : Set E} (he : ‖e‖ = 1)
    (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) (hG : ∀ p ∈ t, ‖G p‖ ≤ MG)
    (hst : MapsTo (unflatten e γ) s t) {z : E} (hz : z ∈ s) :
    ‖flatField e γ G z‖ ≤ (1 + L) * MG :=
  (le_opNorm _ _).trans (mul_le_mul (norm_flattenDeriv_le he hL z) (hG _ (hst hz))
    (norm_nonneg _) (one_add_pos hL).le)

omit [FiniteDimensional ℝ E] in
/-- **Hölder bound for the flattened field**, pointwise form:
`‖G̃ z - G̃ z'‖ ≤ ((1 + L) (1 + L)^α KG + Mγ MG) ‖z - z'‖^α`. -/
theorem norm_flatField_sub_le {MG : ℝ} {KG : ℝ≥0} {G : E → E} {s t : Set E} (he : ‖e‖ = 1)
    (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) (hH : HolderWith Mγ α (fderiv ℝ γ))
    (hGH : HolderOnWith KG α G t) (hG : ∀ p ∈ t, ‖G p‖ ≤ MG) (hst : MapsTo (unflatten e γ) s t)
    {z z' : E} (hz : z ∈ s) (hz' : z' ∈ s) :
    ‖flatField e γ G z - flatField e γ G z'‖ ≤
      ((1 + L) * (1 + L) ^ (α : ℝ) * KG + Mγ * MG) * ‖z - z'‖ ^ (α : ℝ) := by
  have hd : 0 ≤ ‖z - z'‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hMG : 0 ≤ MG := (norm_nonneg _).trans (hG _ (hst hz))
  calc ‖flatField e γ G z - flatField e γ G z'‖ ≤
        ‖flattenDeriv e γ z - flattenDeriv e γ z'‖ * ‖G (unflatten e γ z)‖ +
          ‖flattenDeriv e γ z'‖ * ‖G (unflatten e γ z) - G (unflatten e γ z')‖ :=
        norm_apply_sub_apply_le (flattenDeriv e γ z) (flattenDeriv e γ z') _ _
    _ ≤ Mγ * ‖z - z'‖ ^ (α : ℝ) * MG +
          (1 + L) * (KG * (1 + L) ^ (α : ℝ) * ‖z - z'‖ ^ (α : ℝ)) :=
        add_le_add (mul_le_mul (norm_flattenDeriv_sub_le he hH z z') (hG _ (hst hz))
            (norm_nonneg _) (mul_nonneg Mγ.coe_nonneg hd))
          (mul_le_mul (norm_flattenDeriv_le he hL z')
            (norm_sub_comp_unflatten_le he hγ hL hGH hst hz hz') (norm_nonneg _)
            (one_add_pos hL).le)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- **Hölder bound for the flattened field**: `[G̃]_α ≤ (1 + L) (1 + L)^α KG + Mγ MG`. -/
theorem holderOnWith_flatField {MG : ℝ} {KG : ℝ≥0} {G : E → E} {s t : Set E} (he : ‖e‖ = 1)
    (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) (hH : HolderWith Mγ α (fderiv ℝ γ))
    (hGH : HolderOnWith KG α G t) (hG : ∀ p ∈ t, ‖G p‖ ≤ MG) (hMG : 0 ≤ MG)
    (hst : MapsTo (unflatten e γ) s t) :
    HolderOnWith (Real.toNNReal ((1 + L) * (1 + L) ^ (α : ℝ) * KG + Mγ * MG)) α
      (flatField e γ G) s := by
  have hL1 := one_add_pos hL
  have hLa : 0 ≤ (1 + L) ^ (α : ℝ) := Real.rpow_nonneg hL1.le _
  refine holderOnWith_of_dist_le (add_nonneg (mul_nonneg (mul_nonneg hL1.le hLa) KG.coe_nonneg)
    (mul_nonneg Mγ.coe_nonneg hMG)) fun z hz z' hz' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_flatField_sub_le he hγ hL hH hGH hG hst hz hz'

omit [FiniteDimensional ℝ E] in
/-- Sup bound for the transported datum: `‖D_s (g ∘ Φ)‖ ≤ (1 + L) Mg`. -/
theorem norm_fderivWithin_comp_unflatten_le {Mg : ℝ} {g : E → ℝ} {s t : Set E} (he : ‖e‖ = 1)
    (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) (hg : Differentiable ℝ g)
    (hgM : ∀ p ∈ t, ‖fderiv ℝ g p‖ ≤ Mg) (hst : MapsTo (unflatten e γ) s t)
    (hs : UniqueDiffOn ℝ s) {z : E} (hz : z ∈ s) :
    ‖fderivWithin ℝ (fun z ↦ g (unflatten e γ z)) s z‖ ≤ (1 + L) * Mg := by
  rw [fderivWithin_comp_unflatten hγ (hg _) (hs z hz), mul_comm]
  exact (opNorm_comp_le _ _).trans (mul_le_mul (hgM _ (hst hz))
    (norm_unflattenDeriv_le he hL z) (norm_nonneg _) ((norm_nonneg _).trans (hgM _ (hst hz))))

omit [FiniteDimensional ℝ E] in
/-- **Hölder bound for the transported datum**, pointwise form:
`‖D(g ∘ Φ)(z) - D(g ∘ Φ)(z')‖ ≤ ((1 + L) (1 + L)^α Kg + Mg Mγ) ‖z - z'‖^α`, derivatives within
`s`. -/
theorem norm_fderivWithin_comp_unflatten_sub_le {Mg : ℝ} {Kg : ℝ≥0} {g : E → ℝ} {s t : Set E}
    (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L)
    (hH : HolderWith Mγ α (fderiv ℝ γ)) (hg : Differentiable ℝ g)
    (hgH : HolderOnWith Kg α (fderiv ℝ g) t) (hgM : ∀ p ∈ t, ‖fderiv ℝ g p‖ ≤ Mg)
    (hst : MapsTo (unflatten e γ) s t) (hs : UniqueDiffOn ℝ s) {z z' : E} (hz : z ∈ s)
    (hz' : z' ∈ s) :
    ‖fderivWithin ℝ (fun z ↦ g (unflatten e γ z)) s z -
        fderivWithin ℝ (fun z ↦ g (unflatten e γ z)) s z'‖ ≤
      ((1 + L) * (1 + L) ^ (α : ℝ) * Kg + Mg * Mγ) * ‖z - z'‖ ^ (α : ℝ) := by
  have hd : 0 ≤ ‖z - z'‖ ^ (α : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  have hLa : 0 ≤ (1 + L) ^ (α : ℝ) := Real.rpow_nonneg (one_add_pos hL).le _
  rw [fderivWithin_comp_unflatten hγ (hg _) (hs z hz),
    fderivWithin_comp_unflatten hγ (hg _) (hs z' hz')]
  calc _ ≤ ‖fderiv ℝ g (unflatten e γ z) - fderiv ℝ g (unflatten e γ z')‖ *
          ‖unflattenDeriv e γ z‖ +
        ‖fderiv ℝ g (unflatten e γ z')‖ * ‖unflattenDeriv e γ z - unflattenDeriv e γ z'‖ :=
        norm_comp_sub_comp_le _ _ _ _
    _ ≤ Kg * (1 + L) ^ (α : ℝ) * ‖z - z'‖ ^ (α : ℝ) * (1 + L) +
          Mg * (Mγ * ‖z - z'‖ ^ (α : ℝ)) :=
        add_le_add (mul_le_mul (norm_sub_comp_unflatten_le he hγ hL hgH hst hz hz')
            (norm_unflattenDeriv_le he hL z) (norm_nonneg _)
            (mul_nonneg (mul_nonneg Kg.coe_nonneg hLa) hd))
          (mul_le_mul (hgM _ (hst hz')) (norm_unflattenDeriv_sub_le he hH z z') (norm_nonneg _)
            ((norm_nonneg _).trans (hgM _ (hst hz'))))
    _ = _ := by ring

omit [FiniteDimensional ℝ E] in
/-- **Hölder bound for the transported datum**:
`[D(g ∘ Φ)]_α ≤ (1 + L) (1 + L)^α Kg + Mg Mγ` on `s` (derivatives within `s`). -/
theorem holderOnWith_fderivWithin_comp_unflatten {Mg : ℝ} {Kg : ℝ≥0} {g : E → ℝ}
    {s t : Set E} (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L)
    (hH : HolderWith Mγ α (fderiv ℝ γ)) (hg : Differentiable ℝ g)
    (hgH : HolderOnWith Kg α (fderiv ℝ g) t) (hgM : ∀ p ∈ t, ‖fderiv ℝ g p‖ ≤ Mg)
    (hMg : 0 ≤ Mg) (hst : MapsTo (unflatten e γ) s t) (hs : UniqueDiffOn ℝ s) :
    HolderOnWith (Real.toNNReal ((1 + L) * (1 + L) ^ (α : ℝ) * Kg + Mg * Mγ)) α
      (fderivWithin ℝ (fun z ↦ g (unflatten e γ z)) s) s := by
  have hL1 := one_add_pos hL
  have hLa : 0 ≤ (1 + L) ^ (α : ℝ) := Real.rpow_nonneg hL1.le _
  refine holderOnWith_of_dist_le (add_nonneg (mul_nonneg (mul_nonneg hL1.le hLa) Kg.coe_nonneg)
    (mul_nonneg hMg Mγ.coe_nonneg)) fun z hz z' hz' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_fderivWithin_comp_unflatten_sub_le he hγ hL hH hg hgH hgM hst hs hz hz'

end Bounds

/-! ### Transport of the weak identity -/

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- Integrals over `T = closure (supergraph e γ) ∩ ball x r` of functions vanishing where
`flatten e γ p ∉ ball y s` are integrals over `halfBall e y s` after `Φ = unflatten e γ`. -/
theorem setIntegral_eq_setIntegral_halfBall_comp_unflatten (he : ‖e‖ = 1)
    (hγ : Differentiable ℝ γ) {x y : E} {r s : ℝ}
    (hsub : unflatten e γ '' closedBall y s ⊆ ball x r) (F : E → ℝ)
    (hF : ∀ p ∈ closure (supergraph e γ) ∩ ball x r, flatten e γ p ∉ ball y s → F p = 0) :
    ∫ p in closure (supergraph e γ) ∩ ball x r, F p =
      ∫ z in halfBall e y s, F (unflatten e γ z) := by
  rw [← setIntegral_image_unflatten volume he hγ]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isClosed_closure.measurableSet.inter measurableSet_ball)
    (mapsTo_unflatten_halfBall he hγ.continuous hsub).image_subset fun p hp ↦ ?_
  refine hF p hp.1 fun hpb ↦ hp.2 ⟨flatten e γ p, ⟨ball_subset_closedBall hpb, ?_⟩,
    unflatten_flatten he p⟩
  exact flatten_mem_halfSpace he hγ.continuous hp.1.1

/-- **Transport of a graph Dirichlet solution to a half ball.** If `w` is a Dirichlet solution
on `closure (supergraph e γ) ∩ ball x r` (datum `g` on the graph) and
`unflatten e γ (closedBall y s) ⊆ ball x r`, then `w ∘ unflatten e γ` is a Dirichlet solution on
`halfBall e y s` (datum `g ∘ unflatten e γ` on `flatPart e`) with coefficient `flatCoeff e γ a`,
field `flatField e γ G` and right-hand side `f ∘ unflatten e γ`. -/
theorem IsGraphDirichletSolOn.comp_unflatten {a : E → E →L[ℝ] E} {G : E → E} {f g w : E → ℝ}
    {x y : E} {r s : ℝ} (he : ‖e‖ = 1) (hγ : ContDiff ℝ 1 γ)
    (hw : IsGraphDirichletSolOn e γ a G f g x r w) (hs : 0 < s) (hy : -s < ⟪y, e⟫)
    (hsub : unflatten e γ '' closedBall y s ⊆ ball x r) :
    IsDirichletSolOn e (flatCoeff e γ a) (flatField e γ G) (fun z ↦ f (unflatten e γ z))
      (fun z ↦ g (unflatten e γ z)) y s (fun z ↦ w (unflatten e γ z)) := by
  have hγd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hmaps := mapsTo_unflatten_halfBall he hγd.continuous hsub
  have hHu : UniqueDiffOn ℝ (halfBall e y s) := uniqueDiffOn_halfBall he hs hy
  have hHm : MeasurableSet (halfBall e y s) := measurableSet_halfBall e y s
  refine ⟨hw.1.comp (contDiff_unflatten hγ).contDiffOn hmaps, fun z hz ↦ ?_, fun χ hχ hχ0 ↦ ?_⟩
  · refine hw.2.1 _ ⟨hmaps hz.1, ?_⟩
    change height e γ (unflatten e γ z) = 0
    rw [height_unflatten he]
    exact hz.2
  set φ : E → ℝ := fun p ↦ χ (flatten e γ p) with hφdef
  have hφ : IsTestFn (ball x r) φ := by
    refine ⟨hχ.1.comp (contDiff_flatten hγ),
      hχ.2.1.comp_homeomorph (flattenHomeomorph he hγd.continuous), ?_⟩
    refine (tsupport_comp_subset_preimage χ (continuous_flatten hγd.continuous)).trans ?_
    intro p hp
    rw [← unflatten_flatten he p]
    exact hsub (mem_image_of_mem _ (ball_subset_closedBall (hχ.2.2 hp)))
  have hφ0 : ∀ p ∈ Graph.graph e γ, φ p = 0 := fun p hp ↦ by
    refine hχ0 _ ?_
    change ⟪flatten e γ p, e⟫ = 0
    rw [inner_flatten he]
    exact hp
  have hgradφ : ∀ p, ∇ φ p = adjoint (flattenDeriv e γ p) (∇ χ (flatten e γ p)) := fun p ↦
    gradient_comp_flatten hγd (hχ.1.differentiable one_ne_zero _)
  have hout : ∀ p ∈ closure (supergraph e γ) ∩ ball x r, flatten e γ p ∉ ball y s →
      φ p = 0 ∧ ∇ φ p = 0 := fun p _ hp ↦ by
    obtain ⟨h1, h2⟩ := IsTestFn.eq_zero_and_gradient_eq_zero hχ hp
    exact ⟨h1, by rw [hgradφ, h2, map_zero]⟩
  have hgradφΦ : ∀ z, ∇ φ (unflatten e γ z) = adjoint (flattenDeriv e γ z) (∇ χ z) := fun z ↦ by
    rw [hgradφ, flatten_unflatten he, flattenDeriv_unflatten he]
  have key := hw.2.2 φ hφ hφ0
  have h1 : ∫ z in halfBall e y s, ⟪flatCoeff e γ a z
        (gradientWithin (fun z ↦ w (unflatten e γ z)) (halfBall e y s) z), ∇ χ z⟫ =
      ∫ p in closure (supergraph e γ) ∩ ball x r,
        ⟪a p (gradientWithin w (closure (supergraph e γ) ∩ ball x r) p), ∇ φ p⟫ := by
    rw [setIntegral_eq_setIntegral_halfBall_comp_unflatten he hγd hsub
      (fun p ↦ ⟪a p (gradientWithin w (closure (supergraph e γ) ∩ ball x r) p), ∇ φ p⟫)
      fun p hp hpb ↦ by simp [(hout p hp hpb).2]]
    refine setIntegral_congr_fun hHm fun z hz ↦ ?_
    rw [gradientWithin_comp_unflatten hγd
      ((hw.1.differentiableOn one_ne_zero) _ (hmaps hz)) hmaps (hHu z hz), flatCoeff,
      inner_flatCoeff_apply he, hgradφΦ]
  have h2 : ∫ z in halfBall e y s, ⟪flatField e γ G z, ∇ χ z⟫ =
      ∫ p in closure (supergraph e γ) ∩ ball x r, ⟪G p, ∇ φ p⟫ := by
    rw [setIntegral_eq_setIntegral_halfBall_comp_unflatten he hγd hsub
      (fun p ↦ ⟪G p, ∇ φ p⟫) fun p hp hpb ↦ by simp [(hout p hp hpb).2]]
    refine setIntegral_congr_fun hHm fun z _ ↦ ?_
    rw [flatField, hgradφΦ]
    exact (adjoint_inner_right _ _ _).symm
  have h3 : ∫ z in halfBall e y s, f (unflatten e γ z) * χ z =
      ∫ p in closure (supergraph e γ) ∩ ball x r, f p * φ p := by
    rw [setIntegral_eq_setIntegral_halfBall_comp_unflatten he hγd hsub
      (fun p ↦ f p * φ p) fun p hp hpb ↦ by simp [(hout p hp hpb).1]]
    refine setIntegral_congr_fun hHm fun z _ ↦ ?_
    simp only [hφdef, flatten_unflatten he]
  rw [h1, h2, h3]
  exact key

/-- Measurability transports along `Φ = unflatten e γ`: if `h` is a.e. strongly measurable on
`t` and `Φ s ⊆ t`, then `h ∘ Φ` is a.e. strongly measurable on `s`. -/
theorem aestronglyMeasurable_comp_unflatten {F : Type*} [TopologicalSpace F] {h : E → F}
    {s t : Set E} (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ)
    (hh : AEStronglyMeasurable h (volume.restrict t)) (hst : MapsTo (unflatten e γ) s t) :
    AEStronglyMeasurable (fun z ↦ h (unflatten e γ z)) (volume.restrict s) :=
  (hh.comp_measurePreserving ((measurePreserving_unflatten volume he hγ).restrict_preimage_emb
    (measurableEmbedding_unflatten he hγ.continuous) t)).mono_measure
    (Measure.restrict_mono (fun _ hz ↦ hst hz) le_rfl)

end Measure

end BasicElliptic.Div
