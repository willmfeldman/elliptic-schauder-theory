/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.Graph.Barrier
public import BasicElliptic.Harmonic.Taylor
public import BasicElliptic.Nondiv.Boundary.Model

/-!
# One-step improvement of flatness

Let `E` be a finite-dimensional real inner product space and `ν` a unit vector. Let `D ⊆ E` be
open with `{x ∈ ball 0 1 | ⟪x, ν⟫ > δ} ⊆ D` and `closure D ∩ closedBall 0 1 ⊆ {⟪·, ν⟫ ≥ -δ}`,
and let `u` be continuous on `closure D ∩ closedBall 0 1`, harmonic in `D ∩ ball 0 1`, with
`|u| ≤ 1` and `|u| ≤ δ` on `frontier D ∩ ball 0 1`.

* `BasicElliptic.Graph.exists_linear_approx_of_slab`: for `δ, ρ ≤ 1/16` there is `b` with
  `|b| ≤ C` and `|u x - b ⟪x, ν⟫| ≤ C (δ + ρ²)` on `closure D ∩ ball 0 ρ`, with `C = C(E)`.
* `BasicElliptic.Graph.exists_improvement`: for `0 < α < 1` there are `ρ`, `δ₀`, `Cb` such that
  for `δ ≤ δ₀` the error is at most `ρ ^ (1 + α)` (improvement of flatness).
* `BasicElliptic.Graph.exists_odd_model`: the odd Dirichlet model on `ball 0 r` with clamped
  data, used in the proof.

## Proof

Put `c = δ ν`, `s = δ + ρ²` and `H = ball c (3/8) ∩ {⟪·, ν⟫ > δ} ⊆ D`. Solve the Dirichlet
problem on `ball c (3/8)` with the odd extension (across the plane `⟪·, ν⟫ = δ`) of the data
`u · min 1 ((⟪·, ν⟫ - δ) / s)`; the solution `h` is odd, so `h = 0` on the plane, and `|h| ≤ 1`.
On `frontier H`, the flat-slab estimate `abs_le_of_slab` gives `|u - h| ≤ slabConst E (3δ + ρ²)`
(on the plane `h = 0`, on the sphere `u - h` vanishes where `⟪·, ν⟫ ≥ δ + s`), so the maximum
principle gives the same bound on `H`. Oddness gives `h c = 0` and a purely normal gradient
`b ν` at `c`; the gradient estimate bounds `b`, and the harmonic Taylor bound gives
`|h x - b ⟪x - c, ν⟫| ≤ C ‖x - c‖²`. Points with `⟪x, ν⟫ ≤ δ` are handled by `abs_le_of_slab`.
The improvement follows by choosing `C ρ² ≤ ρ^{1+α}/2` and `C δ₀ ≤ ρ^{1+α}/2`.

## References

* L. Caffarelli, X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS, 1995 (improvement of
  flatness).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §8.11.
-/

open InnerProductSpace Metric Module Set Filter Topology
open scoped ContDiff Laplacian RealInnerProductSpace NNReal

@[expose] public noncomputable section

namespace BasicElliptic.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The odd clamp -/

/-- The odd clamp `t ↦ max (-1) (min 1 (t / s))`. -/
def oddClamp (s t : ℝ) : ℝ := max (-1) (min 1 (t / s))

/-- `oddClamp s` is odd. -/
theorem oddClamp_neg (s t : ℝ) : oddClamp s (-t) = -oddClamp s t := by
  unfold oddClamp
  rw [neg_div]
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- `|oddClamp s t| ≤ 1`. -/
theorem abs_oddClamp_le (s t : ℝ) : |oddClamp s t| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `oddClamp s` is continuous. -/
theorem continuous_oddClamp (s : ℝ) : Continuous (oddClamp s) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const s))

/-- `oddClamp s t ≥ 0` for `t ≥ 0 ≤ s`. -/
theorem oddClamp_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ oddClamp s t :=
  (le_min zero_le_one (div_nonneg ht hs)).trans (le_max_right _ _)

/-- `oddClamp s t = 1` for `0 < s ≤ t`. -/
theorem oddClamp_eq_one {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) : oddClamp s t = 1 := by
  unfold oddClamp
  rw [min_eq_left ((one_le_div hs).2 ht)]
  norm_num

/-! ### The odd model -/

/-- **Odd Dirichlet model with clamped data.** For `v` continuous on `halfBall ν 0 r` with
`|v| ≤ 1`, there is `k`, continuous on `closedBall 0 r`, harmonic in `ball 0 r`, with `|k| ≤ 1`,
`k = 0` on the flat part and `k = v · oddClamp s ⟪·, ν⟫` on the upper half sphere. -/
theorem exists_odd_model {ν : E} (hν : ‖ν‖ = 1) {r : ℝ} (hr : 0 < r) {v : E → ℝ}
    (hv : ContinuousOn v (halfBall ν 0 r)) (hvb : ∀ y ∈ halfBall ν (0 : E) r, |v y| ≤ 1)
    (s : ℝ) :
    ∃ k : E → ℝ, ContinuousOn k (closedBall 0 r) ∧ HarmonicOnNhd k (ball 0 r) ∧
      (∀ y ∈ closedBall (0 : E) r, |k y| ≤ 1) ∧
      (∀ y ∈ closedBall (0 : E) r, ⟪y, ν⟫ = 0 → k y = 0) ∧
      ∀ y ∈ sphere (0 : E) r, 0 ≤ ⟪y, ν⟫ → k y = v y * oddClamp s ⟪y, ν⟫ := by
  have : Nontrivial E := ⟨⟨ν, 0, fun h ↦ by simp [h] at hν⟩⟩
  have hmaps : MapsTo (fold ν) (sphere (0 : E) r) (halfBall ν 0 r) := fun y hy ↦
    ⟨by rw [mem_closedBall_zero_iff, Nondiv.norm_fold ν, mem_sphere_zero_iff_norm.1 hy],
      fold_mem_halfSpace hν y⟩
  have hcont : Continuous fun y : E ↦ ⟪y, ν⟫ := continuous_id.inner continuous_const
  obtain ⟨k, hc, hh, hbd⟩ := exists_harmonic_ball_boundary (0 : E) hr
    (g := fun y ↦ v (fold ν y) * oddClamp s ⟪y, ν⟫)
    ((hv.comp (Nondiv.continuous_fold hν).continuousOn hmaps).mul
      ((continuous_oddClamp s).comp hcont).continuousOn)
  have hx : (0 : E) ∈ flatPart ν := by simp
  have hodd := apply_reflect_eq_neg_of_harmonic_ball hx hr hh hc fun y hy ↦ by
    have hRy : reflect ν y ∈ sphere (0 : E) r := by
      rw [mem_sphere_zero_iff_norm, (reflect ν).norm_map, mem_sphere_zero_iff_norm.1 hy]
    rw [hbd hRy, hbd hy]
    simp only [Nondiv.fold_reflect hν, inner_reflect hν, oddClamp_neg]
    ring
  refine ⟨k, hc, hh, abs_le_of_harmonic_ball hr hh hc fun y hy ↦ ?_, fun y hy hy0 ↦ ?_,
    fun y hy hy0 ↦ ?_⟩
  · rw [hbd hy, abs_mul]
    simpa using mul_le_mul (hvb _ (hmaps hy)) (abs_oddClamp_le s _) (abs_nonneg _) zero_le_one
  · have := hodd y hy
    rw [reflect_eq_self_of_mem_flatPart hν hy0] at this
    linarith
  · rw [hbd hy]
    simp only [fold_of_mem (mem_halfSpace.2 hy0)]

/-! ### The one-step approximation -/

omit [FiniteDimensional ℝ E] in
/-- A point of `ball 0 (1/2)` above the plane `⟪·, ν⟫ = δ` lies in `closure D`. -/
theorem mem_closure_of_inner_ge {ν : E} (hν : ‖ν‖ = 1) {D : Set E} {δ : ℝ}
    (hin : ∀ x ∈ ball (0 : E) 1, δ < ⟪x, ν⟫ → x ∈ D) {p : E} (hp : ‖p‖ < 1 / 2)
    (hpν : δ ≤ ⟪p, ν⟫) : p ∈ closure D ∩ closedBall 0 1 := by
  refine ⟨mem_closure_of_tendsto (f := fun t : ℝ ↦ p + t • ν) (b := 𝓝[>] (0 : ℝ)) ?_ ?_,
    mem_closedBall_zero_iff.2 (by linarith)⟩
  · have : Tendsto (fun t : ℝ ↦ p + t • ν) (𝓝 0) (𝓝 (p + (0 : ℝ) • ν)) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    refine hin _ (mem_ball_zero_iff.2 ?_) ?_
    · calc ‖p + t • ν‖ ≤ ‖p‖ + ‖t • ν‖ := norm_add_le _ _
        _ = ‖p‖ + t := by rw [norm_smul, hν, mul_one, Real.norm_of_nonneg ht.1.le]
        _ < 1 := by linarith [ht.2]
    · rw [inner_add_left, real_inner_smul_left, real_inner_self_of_norm_eq_one hν]
      linarith [ht.1]

variable (E) in
/-- **Normalized one-step linear approximation.** There is `C = C(E) ≥ 0` such that, under the
normalized flat-slab hypotheses with `δ, ρ ≤ 1/16`, `u` is within `C (δ + ρ²)` of a linear
function `b ⟪·, ν⟫` with `|b| ≤ C` on `closure D ∩ ball 0 ρ`. -/
theorem exists_linear_approx_of_slab :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : E) (D : Set E) (δ ρ : ℝ) (u : E → ℝ), ‖ν‖ = 1 → IsOpen D →
      0 ≤ δ → δ ≤ 1 / 16 → 0 < ρ → ρ ≤ 1 / 16 →
      (∀ x ∈ ball (0 : E) 1, δ < ⟪x, ν⟫ → x ∈ D) →
      (∀ x ∈ closure D ∩ closedBall (0 : E) 1, -δ ≤ ⟪x, ν⟫) →
      ContinuousOn u (closure D ∩ closedBall 0 1) → HarmonicOnNhd u (D ∩ ball 0 1) →
      (∀ x ∈ closure D ∩ closedBall (0 : E) 1, |u x| ≤ 1) →
      (∀ x ∈ frontier D ∩ ball (0 : E) 1, |u x| ≤ δ) →
      ∃ b : ℝ, |b| ≤ C ∧
        ∀ x ∈ closure D ∩ ball (0 : E) ρ, |u x - b * ⟪x, ν⟫| ≤ C * (δ + ρ ^ 2) := by
  obtain ⟨C₁, hC₁, hgrad⟩ := exists_norm_fderiv_le_div_of_harmonic E
  obtain ⟨C₂, hC₂, htay⟩ := harmonic_taylor_le E
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = slabConst E := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ slabConst_nonneg
  refine ⟨3 * K + 32 * C₂ + 4 * C₁, by positivity, ?_⟩
  intro ν D δ ρ u hν hD hδ0 hδ1 hρ0 hρ1 hin hout hu hh hbd hfr
  have : Nontrivial E := ⟨⟨ν, 0, fun h ↦ by simp [h] at hν⟩⟩
  set c : E := δ • ν with hc
  have hcν : ⟪c, ν⟫ = δ := by
    rw [hc, real_inner_smul_left, real_inner_self_of_norm_eq_one hν, mul_one]
  have hcn : ‖c‖ = δ := by rw [hc, norm_smul, hν, mul_one, Real.norm_of_nonneg hδ0]
  have hinner : ∀ w : E, ⟪w - c, ν⟫ = ⟪w, ν⟫ - δ := fun w ↦ by rw [inner_sub_left, hcν]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = δ + ρ ^ 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hslab := abs_le_of_slab hν hD hδ0 hout hu hh hbd hfr
  rw [← hK] at hslab
  have hcl := fun p ↦ mem_closure_of_inner_ge hν hin (p := p)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 3 / 8 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; norm_num
  have hball : ∀ w ∈ closedBall c r, ‖w‖ < 1 / 2 := fun w hw ↦ by
    have h1 := norm_le_of_mem_closedBall hw
    rw [hcn] at h1
    linarith
  -- the odd model
  have hvc : ContinuousOn (fun y ↦ u (c + y)) (halfBall ν 0 r) := by
    refine hu.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ ?_
    refine hcl _ (hball _ ?_) ?_
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.1 hy.1
    · rw [inner_add_left, hcν]; linarith [mem_halfSpace.1 hy.2]
  have hvb : ∀ y ∈ halfBall ν (0 : E) r, |u (c + y)| ≤ 1 := fun y hy ↦ by
    refine hbd _ (hcl _ (hball _ ?_) ?_)
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.1 hy.1
    · rw [inner_add_left, hcν]; linarith [mem_halfSpace.1 hy.2]
  obtain ⟨k, hkc, hkh, hkb, hk0, hks⟩ := exists_odd_model hν hr0 hvc hvb s
  have hsub : ∀ w ∈ closedBall c r, w - c ∈ closedBall (0 : E) r := fun w hw ↦ by
    rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
  set h : E → ℝ := fun x ↦ k (x - c) with hhdef
  have hhh : HarmonicOnNhd h (ball c r) := fun x hx ↦ by
    have := HarmonicAt.comp_add_smul (a := -c) (c := 1) (y := x) (u := k)
      (hkh _ (by rw [one_smul, neg_add_eq_sub, mem_ball_zero_iff, ← dist_eq_norm]; exact hx))
    have e : (fun z ↦ k (-c + (1 : ℝ) • z)) = h := by
      funext z; simp only [hhdef, one_smul, neg_add_eq_sub]
    rwa [e] at this
  -- the comparison region
  set H : Set E := ball c r ∩ {w : E | δ < ⟪w, ν⟫} with hH
  have hcont : Continuous fun w : E ↦ ⟪w, ν⟫ := continuous_id.inner continuous_const
  have hHo : IsOpen H := isOpen_ball.inter (isOpen_lt continuous_const hcont)
  have hHb : Bornology.IsBounded H := isBounded_ball.subset inter_subset_left
  have hHcl : closure H ⊆ closedBall c r ∩ {w : E | δ ≤ ⟪w, ν⟫} :=
    closure_minimal (inter_subset_inter ball_subset_closedBall fun w (hw : δ < ⟪w, ν⟫) ↦ hw.le)
      (isClosed_closedBall.inter (isClosed_le continuous_const hcont))
  have hHD : H ⊆ D ∩ ball 0 1 := fun w hw ↦ by
    have hw1 : w ∈ ball (0 : E) 1 :=
      mem_ball_zero_iff.2 (by linarith [hball w (ball_subset_closedBall hw.1)])
    exact ⟨hin w hw1 hw.2, hw1⟩
  have hucH : ContinuousOn u (closure H) :=
    hu.mono fun w hw ↦ hcl w (hball w (hHcl hw).1) (hHcl hw).2
  have hhcH : ContinuousOn h (closure H) :=
    ((hkc.comp (continuous_id.sub continuous_const).continuousOn hsub)).mono
      fun w hw ↦ (hHcl hw).1
  have hhH : HarmonicOnNhd h H := hhh.mono inter_subset_left
  have huH : HarmonicOnNhd u H := hh.mono hHD
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = K * (3 * δ + ρ ^ 2) := ⟨_, rfl⟩
  have hfrH : ∀ w ∈ frontier H, |u w - h w| ≤ m := by
    intro w hw
    have hwc : w ∈ closure H := frontier_subset_closure hw
    have hwn : w ∉ H := by
      have := hw.2; rwa [hHo.interior_eq] at this
    obtain ⟨hw1, hw2⟩ := hHcl hwc
    replace hw2 : δ ≤ ⟪w, ν⟫ := hw2
    have hus := hslab w ⟨(hcl w (hball w hw1) hw2).1, mem_ball_zero_iff.2 (hball w hw1)⟩
    have hmax : max ⟪w, ν⟫ 0 = ⟪w, ν⟫ := max_eq_left (hδ0.trans hw2)
    rw [hmax] at hus
    rcases eq_or_lt_of_le hw2 with hp | hlt
    · have : h w = 0 := hk0 _ (hsub w hw1) (by rw [hinner, ← hp, sub_self])
      rw [this, sub_zero]
      rw [← hp] at hus
      rw [hm]
      nlinarith [mul_nonneg hK0 (sq_nonneg ρ)]
    · have hsph : ‖w - c‖ = r := by
        rcases eq_or_lt_of_le (mem_closedBall.1 hw1) with h1 | h1
        · rwa [← dist_eq_norm]
        · exact absurd ⟨mem_ball.2 h1, hlt⟩ hwn
      have hkw : h w = u w * oddClamp s (⟪w, ν⟫ - δ) := by
        simp only [hhdef]
        rw [hks (w - c) (mem_sphere_zero_iff_norm.2 hsph) (by rw [hinner]; linarith), hinner,
          add_sub_cancel]
      rw [hkw]
      rcases le_or_gt s (⟪w, ν⟫ - δ) with hts | hts
      · rw [oddClamp_eq_one hs0 hts, mul_one, sub_self, abs_zero, hm]; positivity
      · have hφ0 := oddClamp_nonneg hs0.le (show 0 ≤ ⟪w, ν⟫ - δ by linarith)
        have hφ1 := (abs_le.1 (abs_oddClamp_le s (⟪w, ν⟫ - δ))).2
        have e : u w - u w * oddClamp s (⟪w, ν⟫ - δ) = u w * (1 - oddClamp s (⟪w, ν⟫ - δ)) := by
          ring
        rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 1 - oddClamp s (⟪w, ν⟫ - δ) by linarith)]
        calc |u w| * (1 - oddClamp s (⟪w, ν⟫ - δ)) ≤ |u w| * 1 := by
              gcongr; linarith
          _ ≤ K * (⟪w, ν⟫ + δ) := by rw [mul_one]; exact hus
          _ ≤ m := by rw [hm]; exact mul_le_mul_of_nonneg_left (by linarith) hK0
  have hcomp : ∀ w ∈ closure H, |u w - h w| ≤ m := fun w hw ↦ by
    have h1 := le_of_harmonic_boundary hHo hHb (k := fun w ↦ h w + m) huH
      (fun w hw ↦ (hhH w hw).add (harmonicAt_const m)) hucH (hhcH.add continuousOn_const)
      (fun w hw ↦ by linarith [(abs_le.1 (hfrH w hw)).2]) w hw
    have h2 := le_of_harmonic_boundary hHo hHb (k := fun w ↦ u w + m) hhH
      (fun w hw ↦ (huH w hw).add (harmonicAt_const m)) hhcH (hucH.add continuousOn_const)
      (fun w hw ↦ by linarith [(abs_le.1 (hfrH w hw)).1]) w hw
    exact abs_le.2 ⟨by linarith, by linarith⟩
  -- the linear part of the model at the centre
  set L := fderiv ℝ k 0 with hL
  set b : ℝ := L ν with hb
  have hkh' : HarmonicOnNhd k (closedBall 0 (1 / 4)) :=
    hkh.mono (closedBall_subset_ball (by rw [hr]; norm_num))
  have hkb' : ∀ y ∈ closedBall (0 : E) (1 / 4), |k y| ≤ 1 := fun y hy ↦
    hkb y (closedBall_subset_closedBall (by rw [hr]; norm_num) hy)
  have hLn : ‖L‖ ≤ C₁ * 1 / (1 / 4) := hgrad k 0 (1 / 4) 1 (by norm_num) hkh' hkb'
  have hbC : |b| ≤ 4 * C₁ := by
    have := L.le_opNorm ν
    rw [hν, mul_one, Real.norm_eq_abs] at this
    linarith
  have hk00 : k 0 = 0 := hk0 0 (mem_closedBall_self hr0.le) (by simp)
  have hkd : DifferentiableAt ℝ k 0 :=
    (hkh 0 (mem_ball_self hr0)).1.differentiableAt (by norm_num)
  have htan : ∀ z : E, ⟪z, ν⟫ = 0 → L z = 0 := fun z hz ↦ by
    have hp : HasFDerivAt k L ((0 : ℝ) • z) := by rw [zero_smul]; exact hkd.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have hd : HasDerivAt (fun t : ℝ ↦ k (t • z)) (L z) 0 := hp.comp_hasDerivAt (0 : ℝ) hline
    have ht : Tendsto (fun t : ℝ ↦ t • z) (𝓝 0) (𝓝 0) := by
      have := hline.continuousAt.tendsto
      simpa using this
    have h0 : (fun t : ℝ ↦ k (t • z)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [ht (ball_mem_nhds 0 hr0)] with t ht'
      exact hk0 _ (ball_subset_closedBall ht') (by rw [real_inner_smul_left, hz, mul_zero])
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).unique (hd.congr_of_eventuallyEq h0.symm)).symm
  have hlin : ∀ y : E, L y = b * ⟪y, ν⟫ := fun y ↦ by
    have := htan (y - ⟪y, ν⟫ • ν) (by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_of_norm_eq_one hν]; ring)
    rw [map_sub, map_smul, smul_eq_mul] at this
    rw [hb]; linarith
  have htay' : ∀ y : E, ‖y‖ ≤ 1 / 8 → |k y - b * ⟪y, ν⟫| ≤ 16 * C₂ * ‖y‖ ^ 2 := fun y hy ↦ by
    have := (htay k 0 (1 / 4) ‖y‖ 1 (by norm_num) (by linarith) hkh' hkb' y
      (mem_closedBall_zero_iff.2 le_rfl)).2.1
    rw [hk00, sub_zero, sub_zero, ← hL, hlin] at this
    calc |k y - b * ⟪y, ν⟫| ≤ C₂ * 1 * (‖y‖ / (1 / 4)) ^ 2 := this
      _ = 16 * C₂ * ‖y‖ ^ 2 := by ring
  -- conclusion
  refine ⟨b, by linarith, fun x hx ↦ ?_⟩
  obtain ⟨hxD, hxρ⟩ := hx
  have hxn : ‖x‖ < ρ := mem_ball_zero_iff.1 hxρ
  have hbδ : |b| * δ ≤ 4 * C₁ * δ := mul_le_mul_of_nonneg_right hbC hδ0
  by_cases hxp : δ < ⟪x, ν⟫
  · have hxc : ‖x - c‖ ≤ ρ + δ := by
      have := norm_sub_le x c; rw [hcn] at this; linarith
    have hxH : x ∈ H := ⟨mem_ball.2 (by rw [dist_eq_norm, hr]; linarith), hxp⟩
    have e1 := hcomp x (subset_closure hxH)
    have e2 := htay' (x - c) (by linarith)
    rw [hinner] at e2
    have hsq : ‖x - c‖ ^ 2 ≤ 2 * (δ + ρ ^ 2) := by
      have h0 : 0 ≤ ‖x - c‖ := norm_nonneg _
      nlinarith
    have e : u x - b * ⟪x, ν⟫ = (u x - h x) + (k (x - c) - b * (⟪x, ν⟫ - δ)) + -(b * δ) := by
      simp only [hhdef]; ring
    have e3 : |u x - b * ⟪x, ν⟫| ≤ |u x - h x| + |k (x - c) - b * (⟪x, ν⟫ - δ)| + |b| * δ := by
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg hδ0]
      gcongr
      exact abs_add_le _ _
    have e4 : 16 * C₂ * ‖x - c‖ ^ 2 ≤ 32 * C₂ * (δ + ρ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 16 * C₂)]
    have e5 : m ≤ 3 * K * (δ + ρ ^ 2) := by
      rw [hm]; nlinarith [mul_nonneg hK0 (sq_nonneg ρ)]
    linarith [mul_nonneg hC₁ (sq_nonneg ρ)]
  · push Not at hxp
    have hlow : -δ ≤ ⟪x, ν⟫ := hout x ⟨hxD, mem_closedBall_zero_iff.2 (by linarith)⟩
    have hus := hslab x ⟨hxD, mem_ball_zero_iff.2 (by linarith)⟩
    have hmax : max ⟪x, ν⟫ 0 ≤ δ := max_le hxp hδ0
    have hux : |u x| ≤ 2 * K * δ := by nlinarith
    have hbx : |b * ⟪x, ν⟫| ≤ |b| * δ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨hlow, hxp⟩) (abs_nonneg _)
    calc |u x - b * ⟪x, ν⟫| ≤ 2 * K * δ + |b| * δ := (abs_sub _ _).trans (add_le_add hux hbx)
      _ ≤ (3 * K + 32 * C₂ + 4 * C₁) * (δ + ρ ^ 2) := by
        linarith [mul_nonneg hK0 (sq_nonneg ρ), mul_nonneg hC₁ (sq_nonneg ρ),
          mul_nonneg hC₂ (add_nonneg hδ0 (sq_nonneg ρ)), mul_nonneg hK0 hδ0]

/-! ### Improvement of flatness -/

variable (E) in
/-- **Improvement of flatness.** For `0 < α < 1` there are a radius `ρ ∈ (0, 1/16]`, a flatness
threshold `δ₀ > 0` and a slope bound `Cb`, depending only on `E` and `α`, such that under the
normalized flat-slab hypotheses with `δ ≤ δ₀`, `u` is within `ρ ^ (1 + α)` of a linear function
`b ⟪·, ν⟫` with `|b| ≤ Cb` on `closure D ∩ ball 0 ρ`. -/
theorem exists_improvement (α : ℝ≥0) (_hα0 : 0 < α) (hα1 : α < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16 ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (ν : E) (D : Set E) (δ : ℝ) (u : E → ℝ), ‖ν‖ = 1 → IsOpen D → 0 ≤ δ → δ ≤ δ₀ →
      (∀ x ∈ ball (0 : E) 1, δ < ⟪x, ν⟫ → x ∈ D) →
      (∀ x ∈ closure D ∩ closedBall (0 : E) 1, -δ ≤ ⟪x, ν⟫) →
      ContinuousOn u (closure D ∩ closedBall 0 1) → HarmonicOnNhd u (D ∩ ball 0 1) →
      (∀ x ∈ closure D ∩ closedBall (0 : E) 1, |u x| ≤ 1) →
      (∀ x ∈ frontier D ∩ ball (0 : E) 1, |u x| ≤ δ) →
      ∃ b : ℝ, |b| ≤ Cb ∧
        ∀ x ∈ closure D ∩ ball (0 : E) ρ, |u x - b * ⟪x, ν⟫| ≤ ρ ^ (1 + (α : ℝ)) := by
  obtain ⟨C, hC, hmain⟩ := exists_linear_approx_of_slab E
  have hC' : 0 < C + 1 := by linarith
  have ha : 0 < 1 - (α : ℝ) := by
    have : (α : ℝ) < 1 := by exact_mod_cast hα1
    linarith
  set q : ℝ := 1 / (2 * (C + 1)) with hq
  have hq0 : 0 < q := by positivity
  set ρ : ℝ := min (1 / 16) (q ^ (1 / (1 - (α : ℝ)))) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (Real.rpow_pos_of_pos hq0 _)
  have hρa : ρ ^ (1 - (α : ℝ)) ≤ q := by
    calc ρ ^ (1 - (α : ℝ)) ≤ (q ^ (1 / (1 - (α : ℝ)))) ^ (1 - (α : ℝ)) :=
          Real.rpow_le_rpow hρ0.le (min_le_right _ _) ha.le
      _ = q := by
          rw [← Real.rpow_mul hq0.le, div_mul_cancel₀ 1 ha.ne', Real.rpow_one]
  set P : ℝ := ρ ^ (1 + (α : ℝ)) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hρ0 _
  have hsplit : P * ρ ^ (1 - (α : ℝ)) = ρ ^ 2 := by
    rw [hP, ← Real.rpow_add hρ0, show 1 + (α : ℝ) + (1 - α) = 2 by ring, Real.rpow_two]
  have hρsq : (C + 1) * ρ ^ 2 ≤ P / 2 := by
    rw [← hsplit]
    calc (C + 1) * (P * ρ ^ (1 - (α : ℝ))) ≤ (C + 1) * (P * q) := by gcongr
      _ = P / 2 := by rw [hq]; field_simp
  refine ⟨ρ, hρ0, min_le_left _ _, min (1 / 16) (P / (2 * (C + 1))),
    lt_min (by norm_num) (by positivity), C, hC, ?_⟩
  intro ν D δ u hν hD hδ0 hδ hin hout hu hh hbd hfr
  obtain ⟨b, hb, hx⟩ := hmain ν D δ ρ u hν hD hδ0 (hδ.trans (min_le_left _ _)) hρ0
    (min_le_left _ _) hin hout hu hh hbd hfr
  refine ⟨b, hb, fun x hx' ↦ (hx x hx').trans ?_⟩
  have hδ' : (C + 1) * δ ≤ P / 2 := by
    calc (C + 1) * δ ≤ (C + 1) * (P / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) hC'.le
      _ = P / 2 := by field_simp
  have hsum : 0 ≤ δ + ρ ^ 2 := by positivity
  nlinarith

end BasicElliptic.Graph
