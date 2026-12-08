/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Graph
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Geometry of the region above a `C^{1,α}` graph

Let `E` be a real inner product space, `e ∈ E` a unit vector and `f : E → ℝ`. Write
`proj e x = x - ⟪x, e⟫ e` for the orthogonal projection onto `e^⊥` and
`height e f x = ⟪x, e⟫ - f (proj e x)` for the signed vertical height above the graph of
`f ∘ proj e`. The region above the graph is `supergraph e f = {height > 0}`, the graph is
`graph e f = {height = 0}`, and `foot e f x = x - height e f x • e` is the vertical foot point.
The hypotheses on `f` are: differentiable, `HolderWith Mf α (fderiv ℝ f)` and
`‖fderiv ℝ f y‖ ≤ L` for all `y`.

* `BasicElliptic.Graph.abs_sub_sub_fderiv_le`: Taylor's bound
  `|f (a + b) - f a - f' a b| ≤ Mf ‖b‖^{1+α}`.
* `BasicElliptic.Graph.abs_height_sub_le`: `height e f` is `(1 + L)`-Lipschitz.
* `BasicElliptic.Graph.closure_supergraph`, `BasicElliptic.Graph.frontier_supergraph`:
  `closure (supergraph e f) = {height ≥ 0}` and `frontier (supergraph e f) = graph e f`.
* `BasicElliptic.Graph.abs_inner_normalVec_sub_height_le`: the slab identity
  `|⟪x - y, normalVec e f y⟫ - height e f x| ≤ Mf ‖x - y‖^{1+α}` at a graph point `y`, where
  `normalVec e f y = e - ∇(f ∘ proj e)(y)`; its consequences for `unitNormal e f y`
  (`BasicElliptic.Graph.mem_supergraph_of_lt_inner_unitNormal`,
  `BasicElliptic.Graph.neg_le_inner_unitNormal_of_mem_closure`,
  `BasicElliptic.Graph.abs_inner_unitNormal_le_of_mem_graph`).
* `BasicElliptic.Graph.ball_subset_supergraph`,
  `BasicElliptic.Graph.ball_subset_supergraph_inter_ball`: corkscrew balls.
* `BasicElliptic.Graph.uniqueDiffWithinAt_closure_supergraph_inter`: for `U` open,
  `closure (supergraph e f) ∩ U` has unique derivatives at each of its points.

## Proof

Taylor's bound is the mean value inequality for `f - f' a` on `closedBall a ‖b‖`. The slab
identity is Taylor's bound at the base point `proj e y` with increment `proj e (x - y)`. The
corkscrew balls come from the Lipschitz bound for `height`. For unique differentiability, the
segments from `p` to `p + v`, `v` in a fixed small ball around `(s/2) e`, lie in the set, so the
tangent cone at `p` contains an open ball and spans `E`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.2 and §8.11.
-/

open InnerProductSpace Metric Set Filter Topology
open scoped RealInnerProductSpace NNReal

@[expose] public noncomputable section

namespace BasicElliptic.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Taylor's bound -/

/-- Taylor's bound for a function with `α`-Hölder derivative, at an arbitrary base point:
`|f (a + b) - f a - f' a b| ≤ Mf ‖b‖^{1+α}`. -/
theorem abs_sub_sub_fderiv_le {f : E → ℝ} {Mf α : ℝ≥0} (hf : Differentiable ℝ f)
    (hH : HolderWith Mf α (fderiv ℝ f)) (a b : E) :
    |f (a + b) - f a - fderiv ℝ f a b| ≤ Mf * ‖b‖ ^ (1 + (α : ℝ)) := by
  set g : E → ℝ := fun x => f x - fderiv ℝ f a x with hg_def
  have hg : ∀ x, HasFDerivAt g (fderiv ℝ f x - fderiv ℝ f a) x := fun x =>
    (hf x).hasFDerivAt.sub (fderiv ℝ f a).hasFDerivAt
  have hb : ∀ x ∈ closedBall a ‖b‖, ‖fderiv ℝ g x‖ ≤ Mf * ‖b‖ ^ (α : ℝ) := by
    intro x hx
    rw [(hg x).fderiv, ← dist_eq_norm]
    exact hH.dist_le_of_le (mem_closedBall.1 hx)
  have key := (convex_closedBall a ‖b‖).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hg x).differentiableAt) hb (mem_closedBall_self (norm_nonneg b))
    (by simp : a + b ∈ closedBall a ‖b‖)
  have hgab : g (a + b) - g a = f (a + b) - f a - fderiv ℝ f a b := by
    simp only [hg_def, map_add]; ring
  rw [← hgab, ← Real.norm_eq_abs]
  refine key.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, Real.rpow_add' (norm_nonneg b) (by positivity), Real.rpow_one]
  ring

/-! ### The projection onto `e^⊥` -/

/-- `projL e` is `proj e`. -/
@[simp]
theorem projL_apply (e x : E) : projL e x = proj e x := by
  simp [projL, proj, real_inner_comm]

/-- `proj e` is additive. -/
theorem proj_add (e x y : E) : proj e (x + y) = proj e x + proj e y := by
  simp only [← projL_apply, map_add]

/-- `proj e` commutes with subtraction. -/
theorem proj_sub (e x y : E) : proj e (x - y) = proj e x - proj e y := by
  simp only [← projL_apply, map_sub]

/-- `proj e` is continuous. -/
theorem continuous_proj (e : E) : Continuous (proj e) := by
  have h : ⇑(projL e) = proj e := funext (projL_apply e)
  exact h ▸ (projL e).continuous

/-- A unit vector has `⟪e, e⟫ = 1`. -/
theorem real_inner_self_of_norm_eq_one {e : E} (he : ‖e‖ = 1) : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he, one_pow]

/-- `proj e` kills multiples of the unit vector `e`. -/
theorem proj_smul_self {e : E} (he : ‖e‖ = 1) (t : ℝ) : proj e (t • e) = 0 := by
  simp [proj, real_inner_smul_left, he]

/-- `proj e x` is orthogonal to `e`. -/
theorem inner_proj_self {e : E} (he : ‖e‖ = 1) (x : E) : ⟪proj e x, e⟫ = 0 := by
  simp [proj, inner_sub_left, real_inner_smul_left, he]

/-- `proj e` is self-adjoint. -/
theorem inner_proj_left (e x v : E) : ⟪proj e x, v⟫ = ⟪x, proj e v⟫ := by
  simp only [proj, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm e v]
  ring

/-- `‖proj e x‖ ≤ ‖x‖`. -/
theorem norm_proj_le {e : E} (he : ‖e‖ = 1) (x : E) : ‖proj e x‖ ≤ ‖x‖ := by
  have h : ‖proj e x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, e⟫ ^ 2 := by
    rw [proj, norm_sub_sq_real, norm_smul, real_inner_smul_right, he, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  have h2 : ‖proj e x‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [h]; nlinarith [sq_nonneg ⟪x, e⟫]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

/-! ### Height, supergraph, graph and foot point -/

variable {e : E} {f : E → ℝ}

/-- `proj e` ignores vertical translations. -/
theorem proj_add_smul (he : ‖e‖ = 1) (x : E) (t : ℝ) : proj e (x + t • e) = proj e x := by
  rw [proj_add, proj_smul_self he, add_zero]

/-- Moving by `t e` raises the height by `t`. -/
theorem height_add_smul (he : ‖e‖ = 1) (x : E) (t : ℝ) :
    height e f (x + t • e) = height e f x + t := by
  simp only [height, proj_add_smul he, inner_add_left, real_inner_smul_left,
    real_inner_self_of_norm_eq_one he]
  ring

/-- The foot point is a vertical translate of `x`. -/
theorem foot_eq_add_smul (x : E) : foot e f x = x + (-height e f x) • e := by
  rw [foot, neg_smul, sub_eq_add_neg]

/-- The foot point lies on the vertical line through `x`. -/
theorem proj_foot (he : ‖e‖ = 1) (x : E) : proj e (foot e f x) = proj e x := by
  rw [foot_eq_add_smul, proj_add_smul he]

/-- The foot point has height `0`. -/
theorem height_foot (he : ‖e‖ = 1) (x : E) : height e f (foot e f x) = 0 := by
  rw [foot_eq_add_smul, height_add_smul he]; ring

/-- The foot point lies on the graph. -/
theorem foot_mem_graph (he : ‖e‖ = 1) (x : E) : foot e f x ∈ graph e f := height_foot he x

/-- The distance from `x` to its foot point is `|height e f x|`. -/
theorem norm_sub_foot (he : ‖e‖ = 1) (x : E) : ‖x - foot e f x‖ = |height e f x| := by
  rw [foot, sub_sub_cancel, norm_smul, he, mul_one, Real.norm_eq_abs]

/-- A Lipschitz bound for `f` from a bound on its derivative. -/
theorem abs_sub_le_of_fderiv_le {L : ℝ} (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (a b : E) : |f a - f b| ≤ L * ‖a - b‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => hL x)
    (mem_univ b) (mem_univ a)

/-- `height e f` is `(1 + L)`-Lipschitz. -/
theorem abs_height_sub_le (he : ‖e‖ = 1) {L : ℝ} (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (x y : E) :
    |height e f x - height e f y| ≤ (1 + L) * ‖x - y‖ := by
  have h1 : |⟪x - y, e⟫| ≤ ‖x - y‖ := by
    simpa [he] using abs_real_inner_le_norm (x - y) e
  have h2 := abs_sub_le_of_fderiv_le hf hL (proj e x) (proj e y)
  rw [← proj_sub] at h2
  have h3 : L * ‖proj e (x - y)‖ ≤ L * ‖x - y‖ :=
    mul_le_mul_of_nonneg_left (norm_proj_le he _) ((norm_nonneg _).trans (hL 0))
  have h4 : height e f x - height e f y = ⟪x - y, e⟫ - (f (proj e x) - f (proj e y)) := by
    simp only [height, inner_sub_left]; ring
  rw [h4]
  calc _ ≤ |⟪x - y, e⟫| + |f (proj e x) - f (proj e y)| := abs_sub _ _
    _ ≤ _ := by linarith

/-- `height e f` is `(1 + L)`-Lipschitz, as a `LipschitzWith` statement. -/
theorem lipschitzWith_height (he : ‖e‖ = 1) {L : ℝ} (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) :
    LipschitzWith (1 + L).toNNReal (height e f) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm,
      Real.coe_toNNReal _ (by linarith [(norm_nonneg _).trans (hL 0)])]
    exact abs_height_sub_le he hf hL x y

/-- `height e f` is continuous when `f` is. -/
theorem continuous_height (hf : Continuous f) : Continuous (height e f) :=
  (continuous_id.inner continuous_const).sub (hf.comp (continuous_proj e))

/-- The supergraph is open when `f` is continuous. -/
theorem isOpen_supergraph (hf : Continuous f) : IsOpen (supergraph e f) :=
  isOpen_lt continuous_const (continuous_height hf)

/-- The closure of the supergraph is `{x | 0 ≤ height e f x}`. -/
theorem closure_supergraph (he : ‖e‖ = 1) (hf : Continuous f) :
    closure (supergraph e f) = {x | 0 ≤ height e f x} := by
  refine Subset.antisymm (closure_lt_subset_le continuous_const (continuous_height hf)) ?_
  intro x (hx : 0 ≤ height e f x)
  have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 (x + (0 : ℝ) • e)) :=
      tendsto_const_nhds.add (tendsto_id.smul_const e)
    simpa using this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t (htpos : 0 < t)
  change 0 < height e f (x + t • e)
  rw [height_add_smul he]
  linarith

/-- Membership in the closed supergraph. -/
theorem mem_closure_supergraph_iff (he : ‖e‖ = 1) (hf : Continuous f) {x : E} :
    x ∈ closure (supergraph e f) ↔ 0 ≤ height e f x := by
  rw [closure_supergraph he hf]; rfl

/-- The frontier of the supergraph is the graph. -/
theorem frontier_supergraph (he : ‖e‖ = 1) (hf : Continuous f) :
    frontier (supergraph e f) = graph e f := by
  rw [(isOpen_supergraph hf).frontier_eq, closure_supergraph he hf]
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) h1
  · intro (h : height e f x = 0)
    refine ⟨h.ge, fun (h' : 0 < height e f x) => ?_⟩
    rw [h] at h'
    exact lt_irrefl _ h'

/-- The graph lies in the closed supergraph. -/
theorem graph_subset_closure_supergraph (he : ‖e‖ = 1) (hf : Continuous f) :
    graph e f ⊆ closure (supergraph e f) := by
  rw [closure_supergraph he hf]
  intro x (hx : height e f x = 0)
  exact hx.ge

/-! ### The normal vector -/

section Normal

variable [CompleteSpace E]

/-- The gradient of `f ∘ proj e` at `y`: `proj e` applied to the Riesz vector of
`fderiv ℝ f (proj e y)`. -/
def gradF (e : E) (f : E → ℝ) (y : E) : E :=
  proj e ((toDual ℝ E).symm (fderiv ℝ f (proj e y)))

/-- The (non-normalized) upward normal `e - ∇(f ∘ proj e)(y)` to the graph. -/
def normalVec (e : E) (f : E → ℝ) (y : E) : E := e - gradF e f y

/-- The unit upward normal to the graph. -/
def unitNormal (e : E) (f : E → ℝ) (y : E) : E := ‖normalVec e f y‖⁻¹ • normalVec e f y

/-- `gradF e f y` is the gradient of `f ∘ proj e` at `y`. -/
theorem inner_gradF (y v : E) : ⟪gradF e f y, v⟫ = fderiv ℝ f (proj e y) (proj e v) := by
  rw [gradF, inner_proj_left, toDual_symm_apply]

/-- `gradF e f y` is orthogonal to `e`. -/
theorem inner_gradF_self (he : ‖e‖ = 1) (y : E) : ⟪gradF e f y, e⟫ = 0 := by
  have h : proj e e = 0 := by simpa using proj_smul_self he 1
  rw [inner_gradF, h, map_zero]

/-- `‖gradF e f y‖ ≤ ‖fderiv ℝ f (proj e y)‖`. -/
theorem norm_gradF_le (he : ‖e‖ = 1) (y : E) : ‖gradF e f y‖ ≤ ‖fderiv ℝ f (proj e y)‖ :=
  (norm_proj_le he _).trans (LinearIsometryEquiv.norm_map _ _).le

/-- `‖normalVec e f y‖² = 1 + ‖gradF e f y‖²`. -/
theorem norm_normalVec_sq (he : ‖e‖ = 1) (y : E) :
    ‖normalVec e f y‖ ^ 2 = 1 + ‖gradF e f y‖ ^ 2 := by
  rw [normalVec, norm_sub_sq_real, real_inner_comm, inner_gradF_self he, he]
  ring

/-- `1 ≤ ‖normalVec e f y‖`. -/
theorem one_le_norm_normalVec (he : ‖e‖ = 1) (y : E) : 1 ≤ ‖normalVec e f y‖ := by
  have h := norm_normalVec_sq (f := f) he y
  nlinarith [norm_nonneg (normalVec e f y), sq_nonneg ‖gradF e f y‖]

/-- `‖normalVec e f y‖ ≤ 1 + L`. -/
theorem norm_normalVec_le (he : ‖e‖ = 1) {L : ℝ} (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (y : E) :
    ‖normalVec e f y‖ ≤ 1 + L := by
  calc ‖normalVec e f y‖ ≤ ‖e‖ + ‖gradF e f y‖ := norm_sub_le _ _
    _ ≤ 1 + L := by rw [he]; linarith [norm_gradF_le (f := f) he y, hL (proj e y)]

/-- `normalVec e f y ≠ 0`. -/
theorem normalVec_ne_zero (he : ‖e‖ = 1) (y : E) : normalVec e f y ≠ 0 := by
  intro h
  have := one_le_norm_normalVec (f := f) he y
  rw [h, norm_zero] at this
  linarith

/-- `unitNormal e f y` is a unit vector. -/
theorem norm_unitNormal (he : ‖e‖ = 1) (y : E) : ‖unitNormal e f y‖ = 1 :=
  norm_smul_inv_norm (normalVec_ne_zero he y)

/-- Inner products with the unit normal. -/
theorem inner_unitNormal (v y : E) :
    ⟪v, unitNormal e f y⟫ = ‖normalVec e f y‖⁻¹ * ⟪v, normalVec e f y⟫ := by
  rw [unitNormal, real_inner_smul_right]

variable {Mf α : ℝ≥0}

/-- The slab identity: at a graph point `y`, the normal coordinate `⟪x - y, normalVec e f y⟫`
agrees with `height e f x` up to `Mf ‖x - y‖^{1+α}`. -/
theorem abs_inner_normalVec_sub_height_le (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hH : HolderWith Mf α (fderiv ℝ f)) {y : E} (hy : y ∈ graph e f) (x : E) :
    |⟪x - y, normalVec e f y⟫ - height e f x| ≤ Mf * ‖x - y‖ ^ (1 + (α : ℝ)) := by
  have hT := abs_sub_sub_fderiv_le hf hH (proj e y) (proj e (x - y))
  have h1 : proj e y + proj e (x - y) = proj e x := by rw [proj_sub]; abel
  rw [h1] at hT
  have hy' : ⟪y, e⟫ - f (proj e y) = 0 := hy
  have h2 : ⟪x - y, normalVec e f y⟫ - height e f x =
      f (proj e x) - f (proj e y) - fderiv ℝ f (proj e y) (proj e (x - y)) := by
    rw [normalVec, inner_sub_right, real_inner_comm (gradF e f y) (x - y), inner_gradF,
      inner_sub_left, height]
    linarith
  rw [h2]
  refine hT.trans (mul_le_mul_of_nonneg_left ?_ Mf.coe_nonneg)
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_proj_le he _) (by positivity)

/-- Points well above the tangent plane at a graph point lie in the supergraph. -/
theorem mem_supergraph_of_lt_inner_unitNormal (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hH : HolderWith Mf α (fderiv ℝ f)) {x y : E} (hy : y ∈ graph e f)
    (hx : Mf * ‖x - y‖ ^ (1 + (α : ℝ)) < ⟪x - y, unitNormal e f y⟫) :
    x ∈ supergraph e f := by
  have hS := abs_le.1 (abs_inner_normalVec_sub_height_le he hf hH hy x)
  have hN := one_le_norm_normalVec (f := f) he y
  have hR : 0 ≤ (Mf : ℝ) * ‖x - y‖ ^ (1 + (α : ℝ)) := by positivity
  rw [inner_unitNormal, lt_inv_mul_iff₀ (by linarith)] at hx
  change 0 < height e f x
  nlinarith

/-- Points of the closed supergraph lie above the tangent plane at a graph point, up to
`Mf ‖x - y‖^{1+α}`. -/
theorem neg_le_inner_unitNormal_of_mem_closure (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hH : HolderWith Mf α (fderiv ℝ f)) {x y : E} (hy : y ∈ graph e f)
    (hx : x ∈ closure (supergraph e f)) :
    -(Mf * ‖x - y‖ ^ (1 + (α : ℝ))) ≤ ⟪x - y, unitNormal e f y⟫ := by
  have hS := abs_le.1 (abs_inner_normalVec_sub_height_le he hf hH hy x)
  have hN := one_le_norm_normalVec (f := f) he y
  have hR : 0 ≤ (Mf : ℝ) * ‖x - y‖ ^ (1 + (α : ℝ)) := by positivity
  have hh := (mem_closure_supergraph_iff he hf.continuous).1 hx
  rw [inner_unitNormal, le_inv_mul_iff₀ (by linarith)]
  nlinarith

/-- Graph points lie within `Mf ‖x - y‖^{1+α}` of the tangent plane at a graph point. -/
theorem abs_inner_unitNormal_le_of_mem_graph (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hH : HolderWith Mf α (fderiv ℝ f)) {x y : E} (hy : y ∈ graph e f) (hx : x ∈ graph e f) :
    |⟪x - y, unitNormal e f y⟫| ≤ Mf * ‖x - y‖ ^ (1 + (α : ℝ)) := by
  have hS := abs_inner_normalVec_sub_height_le he hf hH hy x
  have hx' : height e f x = 0 := hx
  rw [hx', sub_zero] at hS
  have hN := one_le_norm_normalVec (f := f) he y
  rw [inner_unitNormal, abs_mul, abs_inv, abs_norm]
  calc ‖normalVec e f y‖⁻¹ * |⟪x - y, normalVec e f y⟫| ≤ 1 * |⟪x - y, normalVec e f y⟫| :=
        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hN) (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hS

end Normal

/-! ### Corkscrew balls -/

variable {L : ℝ}

/-- A point at height `h` is the centre of a ball of radius `h / (1 + L)` in the supergraph
(empty unless `h > 0`). -/
theorem ball_subset_supergraph (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (x : E) :
    ball x (height e f x / (1 + L)) ⊆ supergraph e f := by
  have hL0 : 0 < 1 + L := by linarith [(norm_nonneg _).trans (hL 0)]
  intro z hz
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ hL0] at hz
  have h := abs_le.1 (abs_height_sub_le he hf hL z x)
  change 0 < height e f z
  nlinarith

/-- The corkscrew condition: for `p` in the closed supergraph and `s > 0`, the ball of radius
`s / (4 (1 + L))` around `p + (s / 2) e` lies in `supergraph e f ∩ ball p s`. -/
theorem ball_subset_supergraph_inter_ball (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) {p : E} (hp : p ∈ closure (supergraph e f)) {s : ℝ}
    (hs : 0 < s) :
    ball (p + (s / 2) • e) (s / (4 * (1 + L))) ⊆ supergraph e f ∩ ball p s := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hp' := (mem_closure_supergraph_iff he hf.continuous).1 hp
  have hq : height e f (p + (s / 2) • e) = height e f p + s / 2 := height_add_smul he p _
  have hr : s / (4 * (1 + L)) ≤ s / 4 :=
    div_le_div_of_nonneg_left hs.le (by norm_num) (by nlinarith)
  intro z hz
  have hz' : ‖z - (p + (s / 2) • e)‖ < s / 4 := by
    rw [mem_ball, dist_eq_norm] at hz; linarith
  refine ⟨ball_subset_supergraph he hf hL (p + (s / 2) • e) ?_, ?_⟩
  · refine ball_subset_ball ?_ hz
    rw [hq]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [mem_ball, dist_eq_norm]
    have h1 : z - p = (z - (p + (s / 2) • e)) + (s / 2) • e := by abel
    calc ‖z - p‖ ≤ ‖z - (p + (s / 2) • e)‖ + ‖(s / 2) • e‖ := by
          rw [h1]; exact norm_add_le _ _
      _ < s / 4 + s / 2 := by
          rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
      _ ≤ s := by linarith

/-! ### Unique differentiability -/

/-- For `U` open, `closure (supergraph e f) ∩ U` has unique derivatives at each of its
points: the tangent cone at `p` contains an open ball of directions around `e`. -/
theorem uniqueDiffWithinAt_closure_supergraph_inter (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) {U : Set E} (hU : IsOpen U) {p : E}
    (hp : p ∈ closure (supergraph e f) ∩ U) :
    UniqueDiffWithinAt ℝ (closure (supergraph e f) ∩ U) p := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU p hp.2
  set ρ := s / (4 * (1 + L)) with hρ_def
  have hρ : 0 < ρ := by positivity
  have hsub : ball ((s / 2) • e) ρ ⊆ tangentConeAt ℝ (closure (supergraph e f) ∩ U) p := by
    intro v hv
    have hv' : ‖v - (s / 2) • e‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hv
    have hseg : segment ℝ p (p + v) ⊆ closure (supergraph e f) ∩ U := by
      rw [segment_eq_image']
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      simp only [add_sub_cancel_left]
      rcases ht0.eq_or_lt with rfl | htpos
      · simpa using hp
      have hmem : p + t • v ∈ ball (p + ((t * s) / 2) • e) ((t * s) / (4 * (1 + L))) := by
        rw [mem_ball, dist_eq_norm]
        have h1 : p + t • v - (p + ((t * s) / 2) • e) = t • (v - (s / 2) • e) := by
          rw [smul_sub, smul_smul, mul_div_assoc]; abel
        rw [h1, norm_smul, Real.norm_of_nonneg ht0]
        calc t * ‖v - (s / 2) • e‖ < t * ρ := mul_lt_mul_of_pos_left hv' htpos
          _ = _ := by rw [hρ_def]; ring
      obtain ⟨h1, h2⟩ :=
        ball_subset_supergraph_inter_ball he hf hL hp.1 (mul_pos htpos hs) hmem
      exact ⟨subset_closure h1, hsU (ball_subset_ball (by nlinarith) h2)⟩
    simpa using mem_tangentConeAt_of_segment_subset hseg
  have htop : Submodule.span ℝ (tangentConeAt ℝ (closure (supergraph e f) ∩ U) p) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨(s / 2) • e, interior_mono (hsub.trans Submodule.subset_span) ?_⟩
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self hρ
  exact ⟨by rw [htop, Submodule.top_coe]; exact dense_univ, subset_closure hp⟩

end BasicElliptic.Graph
