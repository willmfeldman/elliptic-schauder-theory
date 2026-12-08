/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.DirichletBall
public import ViscositySolns.Applications.Laplace.ExteriorSphere
import ViscositySolns.Applications.Laplace.Dirichlet

/-!
# The Dirichlet problem under a uniform exterior sphere condition

Let `E` be a finite-dimensional real inner product space.

* `BasicElliptic.UniformExteriorSphereOn U`: there is `R > 0` such that every point `x₀` of
  `frontier U` lies on a sphere `sphere y R` whose open ball misses `closure U`. This is the
  `viscosity_solns` condition `ViscositySolns.UniformExteriorSphere`, stated in a general
  (pseudo)metric space.
* `BasicElliptic.UniformExteriorSphereOn.image`, `BasicElliptic.uniformExteriorSphereOn_image_iff`:
  invariance under isometry equivalences; `BasicElliptic.uniformExteriorSphere_repr_image_iff`
  identifies the condition with `ViscositySolns.UniformExteriorSphere` in the coordinates of
  `stdOrthonormalBasis ℝ E`.
* `BasicElliptic.UniformExteriorSphereOn.exists_radius_le`: the radius may be taken small;
  `BasicElliptic.uniformExteriorSphereOn_ball`: balls;
  `BasicElliptic.UniformExteriorSphereOn.inter`: intersections;
  `BasicElliptic.uniformExteriorSphereOn_of_contDiff_levelSet`: bounded `C²` sublevel sets with
  nonvanishing gradient on the boundary.
* `BasicElliptic.exists_harmonic_modulus_of_uniformExteriorSphere`: for `U` bounded, open and
  with a uniform exterior sphere, and data `g` that are `K`-Lipschitz on `closure U` and bounded
  by `M`, there is `h ∈ C(closure U)`, harmonic in `U`, with `h = g` on `frontier U` and
  `|h x - g x₀| ≤ ϖ ‖x - x₀‖` for `x₀ ∈ frontier U`, `x ∈ closure U`, where `ϖ → 0` at
  `0⁺` depends only on `U`, `K` and `M`.
* `BasicElliptic.exists_harmonic_of_uniformExteriorSphere`: the same existence statement for
  Lipschitz data, without the modulus.

## Proof

`ViscositySolns.dirichlet_harmonic_modulus_of_uniformExteriorSphere` (Perron's method with
exterior-sphere barriers, then Weyl's lemma) solves the problem on
`EuclideanSpace ℝ (Fin (finrank ℝ E))`. We transport it to `E` along the linear isometry
`(stdOrthonormalBasis ℝ E).repr`, which preserves the exterior sphere condition, Lipschitz
constants, distances and harmonicity (`HarmonicOnNhd.comp_linearIsometryEquiv`). The bound `M`
on `g` comes from compactness of `closure U`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §2.8.
-/

open InnerProductSpace Metric Module Set Filter Topology
open scoped Gradient NNReal

@[expose] public section

namespace BasicElliptic

/-! ### The exterior sphere condition -/

section Metric

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- **Uniform exterior sphere condition.** There is a radius `R > 0` such that every point `x₀`
of `frontier U` lies on a sphere of radius `R` about some `y` whose open ball misses
`closure U`. Same shape as `ViscositySolns.UniformExteriorSphere`. -/
def UniformExteriorSphereOn (U : Set E) : Prop :=
  ∃ R > 0, ∀ x₀ ∈ frontier U, ∃ y, dist x₀ y = R ∧ ∀ x ∈ closure U, R ≤ dist x y

/-- The uniform exterior sphere condition is preserved by isometry equivalences. -/
theorem UniformExteriorSphereOn.image {U : Set E} (hU : UniformExteriorSphereOn U)
    (f : E ≃ᵢ F) : UniformExteriorSphereOn (f '' U) := by
  obtain ⟨R, hR, hext⟩ := hU
  refine ⟨R, hR, fun z₀ hz₀ ↦ ?_⟩
  rw [← f.coe_toHomeomorph, ← f.toHomeomorph.image_frontier, f.coe_toHomeomorph] at hz₀
  obtain ⟨x₀, hx₀, rfl⟩ := hz₀
  obtain ⟨y, hy, hcl⟩ := hext x₀ hx₀
  refine ⟨f y, by rw [f.dist_eq, hy], fun z hz ↦ ?_⟩
  rw [← f.coe_toHomeomorph, ← f.toHomeomorph.image_closure, f.coe_toHomeomorph] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [f.dist_eq]
  exact hcl x hx

/-- The uniform exterior sphere condition is invariant under isometry equivalences. -/
theorem uniformExteriorSphereOn_image_iff {U : Set E} (f : E ≃ᵢ F) :
    UniformExteriorSphereOn (f '' U) ↔ UniformExteriorSphereOn U := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image f⟩
  have := h.image f.symm
  rwa [← Set.image_comp, f.symm_comp_self, Set.image_id] at this

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An exterior sphere of radius `R` at `x₀` can be replaced by one of radius `R' ∈ (0, R]`
touching at the same point: shrink the centre towards `x₀`. -/
theorem exists_exteriorSphere_of_le {U : Set E} {x₀ y : E} {R R' : ℝ}
    (hR' : 0 < R') (hR'R : R' ≤ R) (hy : dist x₀ y = R) (hU : ∀ x ∈ U, R ≤ dist x y) :
    ∃ y', dist x₀ y' = R' ∧ ∀ x ∈ U, R' ≤ dist x y' := by
  have hR : 0 < R := hR'.trans_le hR'R
  refine ⟨x₀ + (R' / R) • (y - x₀), ?_, fun x hx ↦ ?_⟩
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, ← dist_eq_norm', hy,
      Real.norm_of_nonneg (by positivity)]
    field_simp
  · have hyy' : dist y (x₀ + (R' / R) • (y - x₀)) = R - R' := by
      have : y - (x₀ + (R' / R) • (y - x₀)) = (1 - R' / R) • (y - x₀) := by
        rw [sub_smul, one_smul]; abel
      have hyx : ‖y - x₀‖ = R := by rw [← dist_eq_norm, dist_comm, hy]
      have hnn : 0 ≤ 1 - R' / R := by rw [sub_nonneg, div_le_one hR]; exact hR'R
      rw [dist_eq_norm, this, norm_smul, hyx, Real.norm_of_nonneg hnn]
      field_simp
    have := dist_triangle x (x₀ + (R' / R) • (y - x₀)) y
    linarith [hU x hx, dist_comm (x₀ + (R' / R) • (y - x₀)) y]

/-- Under the uniform exterior sphere condition, the radius can be taken `≤ R₀`. -/
theorem UniformExteriorSphereOn.exists_radius_le {U : Set E} (hU : UniformExteriorSphereOn U)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ R > 0, R ≤ R₀ ∧
      ∀ x₀ ∈ frontier U, ∃ y, dist x₀ y = R ∧ ∀ x ∈ closure U, R ≤ dist x y := by
  obtain ⟨R, hR, hext⟩ := hU
  refine ⟨min R R₀, lt_min hR hR₀, min_le_right _ _, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨y, hy, hcl⟩ := hext x₀ hx₀
  exact exists_exteriorSphere_of_le (lt_min hR hR₀) (min_le_left _ _) hy hcl

/-- A ball satisfies the uniform exterior sphere condition with its own radius: at `x₀` use the
ball about the reflection `x₀ + (x₀ - c)` of the centre through `x₀`. -/
theorem uniformExteriorSphereOn_ball (c : E) {t : ℝ} (ht : 0 < t) :
    UniformExteriorSphereOn (ball c t) := by
  refine ⟨t, ht, fun x₀ hx₀ ↦ ⟨x₀ + (x₀ - c), ?_, fun x hx ↦ ?_⟩⟩ <;>
    have hx₀t : dist x₀ c = t := frontier_ball_subset_sphere hx₀
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, ← dist_eq_norm, hx₀t]
  · have hxc : dist x c ≤ t := closure_ball_subset_closedBall hx
    have hyc : dist (x₀ + (x₀ - c)) c = 2 * t := by
      have : x₀ + (x₀ - c) - c = (2 : ℝ) • (x₀ - c) := by rw [two_smul]; abel
      rw [dist_eq_norm, this, norm_smul, ← dist_eq_norm, hx₀t, Real.norm_two]
    have := dist_triangle (x₀ + (x₀ - c)) x c
    linarith [dist_comm x (x₀ + (x₀ - c))]

/-- **Intersections.** If `U` and `V` satisfy the uniform exterior sphere condition, so does
`U ∩ V`, with the smaller radius: `frontier (U ∩ V) ⊆ frontier U ∪ frontier V` and
`closure (U ∩ V)` lies in both closures. -/
theorem UniformExteriorSphereOn.inter {U V : Set E} (hU : UniformExteriorSphereOn U)
    (hV : UniformExteriorSphereOn V) : UniformExteriorSphereOn (U ∩ V) := by
  obtain ⟨RU, hRU, hextU⟩ := hU
  obtain ⟨RV, hRV, hextV⟩ := hV
  refine ⟨min RU RV, lt_min hRU hRV, fun x₀ hx₀ ↦ ?_⟩
  rcases frontier_inter_subset U V hx₀ with ⟨hx₀U, -⟩ | ⟨-, hx₀V⟩
  · obtain ⟨y, hy, hcl⟩ := hextU x₀ hx₀U
    obtain ⟨y', hy', hcl'⟩ :=
      exists_exteriorSphere_of_le (lt_min hRU hRV) (min_le_left _ _) hy hcl
    exact ⟨y', hy', fun x hx ↦ hcl' x (closure_mono inter_subset_left hx)⟩
  · obtain ⟨y, hy, hcl⟩ := hextV x₀ hx₀V
    obtain ⟨y', hy', hcl'⟩ :=
      exists_exteriorSphere_of_le (lt_min hRU hRV) (min_le_right _ _) hy hcl
    exact ⟨y', hy', fun x hx ↦ hcl' x (closure_mono inter_subset_right hx)⟩

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the coordinates of `stdOrthonormalBasis ℝ E`, `UniformExteriorSphereOn` is the
`viscosity_solns` condition `ViscositySolns.UniformExteriorSphere`. -/
theorem uniformExteriorSphere_repr_image_iff {U : Set E} :
    ViscositySolns.UniformExteriorSphere ((stdOrthonormalBasis ℝ E).repr '' U) ↔
      UniformExteriorSphereOn U :=
  uniformExteriorSphereOn_image_iff (stdOrthonormalBasis ℝ E).repr.toIsometryEquiv

/-- A bounded sublevel set `{ρ < 0}` of a `C²` function whose gradient does not vanish on the
boundary satisfies the uniform exterior sphere condition
(`ViscositySolns.uniformExteriorSphere_of_contDiff_levelSet`, transported to `E`). -/
theorem uniformExteriorSphereOn_of_contDiff_levelSet {U : Set E} (hUb : Bornology.IsBounded U)
    (hC2 : ∃ ρ : E → ℝ, ContDiff ℝ 2 ρ ∧ U = {x | ρ x < 0} ∧
      ∀ x ∈ frontier U, ∇ ρ x ≠ 0) :
    UniformExteriorSphereOn U := by
  obtain ⟨ρ, hρ, hUeq, hgrad⟩ := hC2
  set e := (stdOrthonormalBasis ℝ E).repr
  rw [← uniformExteriorSphere_repr_image_iff]
  refine ViscositySolns.uniformExteriorSphere_of_contDiff_levelSet
    (e.lipschitzWith.isBounded_image hUb) ⟨ρ ∘ e.symm, hρ.comp e.symm.contDiff, ?_, ?_⟩
  · rw [hUeq, e.image_eq_preimage_symm]
    rfl
  · intro z hz
    rw [← e.coe_toHomeomorph, ← e.toHomeomorph.image_frontier, e.coe_toHomeomorph] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    intro h0
    refine hgrad x hx ?_
    have h1 : fderiv ℝ (ρ ∘ e.symm) (e x) = 0 := by
      simpa [gradient] using h0
    change fderiv ℝ (ρ ∘ e.symm.toContinuousLinearEquiv) (e x) = 0 at h1
    rw [e.symm.toContinuousLinearEquiv.comp_right_fderiv] at h1
    have h2 : fderiv ℝ ρ x = 0 := by
      ext v
      have := congrArg (fun L ↦ L (e v)) h1
      simpa using this
    simp [gradient, h2]

/-- The Euclidean case of `exists_harmonic_modulus_of_uniformExteriorSphere`, from
`viscosity_solns`, in the form used here. -/
private theorem exists_harmonic_modulus_euclidean {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hext : ViscositySolns.UniformExteriorSphere U) (K : ℝ≥0) (M : ℝ) :
    ∃ ϖ : ℝ → ℝ, Tendsto ϖ (𝓝[≥] 0) (𝓝 0) ∧
      ∀ g : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzOnWith K g (closure U) →
        (∀ x ∈ closure U, |g x| ≤ M) →
        ∃ h : EuclideanSpace ℝ (Fin d) → ℝ, ContinuousOn h (closure U) ∧
          HarmonicOnNhd h U ∧ (∀ x ∈ frontier U, h x = g x) ∧
          ∀ x₀ ∈ frontier U, ∀ x ∈ closure U, |h x - g x₀| ≤ ϖ ‖x - x₀‖ := by
  obtain ⟨ϖ, hϖ, hsol⟩ :=
    ViscositySolns.dirichlet_harmonic_modulus_of_uniformExteriorSphere hU hUb hext K M
  refine ⟨ϖ, hϖ, fun g hg hM ↦ ?_⟩
  obtain ⟨h, hc, h2, hΔ, hfr, hmod⟩ := hsol g hg hM
  exact ⟨h, hc, (harmonicOnNhd_iff_contDiffOn_laplacian_eq_zero hU).2 ⟨h2, hΔ⟩, hfr, hmod⟩

/-- **The harmonic Dirichlet problem under a uniform exterior sphere condition, with a uniform
boundary modulus.** Let `U` be bounded, open, with a uniform exterior sphere. There is a modulus
`ϖ` (`ϖ t → 0` as `t → 0⁺`), depending only on `U`, `K` and `M`, such that for all data `g`,
`K`-Lipschitz on `closure U` with `|g| ≤ M` there, some `h` continuous on `closure U` and
harmonic in `U` equals `g` on `frontier U` and satisfies `|h x - g x₀| ≤ ϖ ‖x - x₀‖` for
`x₀ ∈ frontier U` and `x ∈ closure U`. -/
theorem exists_harmonic_modulus_of_uniformExteriorSphere {U : Set E} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hext : UniformExteriorSphereOn U) (K : ℝ≥0) (M : ℝ) :
    ∃ ϖ : ℝ → ℝ, Tendsto ϖ (𝓝[≥] 0) (𝓝 0) ∧
      ∀ g : E → ℝ, LipschitzOnWith K g (closure U) → (∀ x ∈ closure U, |g x| ≤ M) →
        ∃ h : E → ℝ, ContinuousOn h (closure U) ∧ HarmonicOnNhd h U ∧
          (∀ x ∈ frontier U, h x = g x) ∧
          ∀ x₀ ∈ frontier U, ∀ x ∈ closure U, |h x - g x₀| ≤ ϖ ‖x - x₀‖ := by
  set e := (stdOrthonormalBasis ℝ E).repr
  set U' := e '' U
  have hcl : closure U' = e '' closure U := (e.toHomeomorph.image_closure U).symm
  have hfr : frontier U' = e '' frontier U := (e.toHomeomorph.image_frontier U).symm
  have hU' : IsOpen U' := e.toHomeomorph.isOpenMap U hU
  obtain ⟨ϖ, hϖ, hsol⟩ := exists_harmonic_modulus_euclidean hU'
    (e.lipschitzWith.isBounded_image hUb) (uniformExteriorSphere_repr_image_iff.2 hext) K M
  refine ⟨ϖ, hϖ, fun g hg hM ↦ ?_⟩
  have hg' : LipschitzOnWith K (g ∘ e.symm) (closure U') := by
    rw [hcl, e.image_eq_preimage_symm]
    intro x hx y hy
    simpa [e.symm.edist_map] using hg hx hy
  obtain ⟨h, hc, hh, hb, hmod⟩ := hsol (g ∘ e.symm) hg' fun x hx ↦ by
    rw [hcl, e.image_eq_preimage_symm] at hx
    exact hM _ hx
  have hmaps : MapsTo e (closure U) (closure U') := by
    rw [hcl]; exact mapsTo_image _ _
  refine ⟨h ∘ e, hc.comp e.continuous.continuousOn hmaps, fun x hx ↦
    HarmonicAt.comp_linearIsometryEquiv e (hh _ (mem_image_of_mem _ hx)), fun x hx ↦ ?_,
    fun x₀ hx₀ x hx ↦ ?_⟩
  · simpa using hb (e x) (hfr ▸ mem_image_of_mem _ hx)
  · have := hmod (e x₀) (hfr ▸ mem_image_of_mem _ hx₀) (e x) (hmaps hx)
    simpa [← map_sub, e.norm_map] using this

/-- **The harmonic Dirichlet problem under a uniform exterior sphere condition.** If `U` is
bounded, open, with a uniform exterior sphere, and `g` is Lipschitz on `closure U`, there is
`h`, continuous on `closure U` and harmonic in `U`, with `h = g` on `frontier U`. -/
theorem exists_harmonic_of_uniformExteriorSphere {U : Set E} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hext : UniformExteriorSphereOn U) {K : ℝ≥0} {g : E → ℝ}
    (hg : LipschitzOnWith K g (closure U)) :
    ∃ h : E → ℝ, ContinuousOn h (closure U) ∧ HarmonicOnNhd h U ∧
      ∀ x ∈ frontier U, h x = g x := by
  obtain ⟨M, hM⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨_, -, hsol⟩ := exists_harmonic_modulus_of_uniformExteriorSphere hU hUb hext K M
  obtain ⟨h, hc, hh, hb, -⟩ := hsol g hg fun x hx ↦ by simpa using hM x hx
  exact ⟨h, hc, hh, hb⟩

end InnerProduct

end BasicElliptic
