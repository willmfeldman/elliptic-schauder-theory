/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Harmonic.Graph.Geometry
public import BasicElliptic.Harmonic.Taylor
public import BasicElliptic.Holder.LinApprox

/-!
# From boundary expansions to `C^{1,α}` above a Lipschitz graph

Let `E` be a finite-dimensional real inner product space, `‖e‖ = 1`, `f` differentiable with
`‖fderiv ℝ f‖ ≤ L`, `K = 1 + L`, and put `T = closure (supergraph e f) ∩ ball x₀ r`,
`S = closure (supergraph e f) ∩ closedBall x₀ (r / 2)`. Let `u` be harmonic on
`supergraph e f ∩ ball x₀ r` with oscillation at most `O` on `T`, `0 < r₀ ≤ r / 8`, and suppose
that at each graph point `y ∈ closedBall x₀ (3 r / 4)` there is a slope `Λb y`, `‖Λb y‖ ≤ B`,
with `|u z - u y - Λb y (z - y)| ≤ A ‖z - y‖^{1+α}` for `z` in the closed supergraph,
`‖z - y‖ < r₀`. With `Λ = glueSlope e f u Λb` (`Λb` on the graph, `fderiv ℝ u` above it),
`ρ₀ = r₀ / (16 K)`, `κ = 1 / (4 K)` and `C₀ = glueConst E`:

* `BasicElliptic.Graph.linApproxOn_glue`: `LinApproxOn α (C₀ K² (A + O / r₀^{1+α})) ρ₀ u Λ S T`;
* `BasicElliptic.Graph.corkscrewIn_glue`: `CorkscrewIn κ ρ₀ S T`;
* `BasicElliptic.Graph.norm_glueSlope_le`: `‖Λ p‖ ≤ B + C₀ K (A r₀^α + O / r₀)` on `S`;
* `BasicElliptic.Graph.c1Holder_of_boundary_expansions`: hence `fderivWithin ℝ u T = Λ` on
  `S`, it is `α`-Hölder there with the explicit constant of `linApproxHolderConst`, and bounded.

## Proof

Let `x` lie at height `h > 0` with foot point `y`, so `‖x - y‖ = h`.

* Near the graph (`h ≤ r₀ / 4`): `u - (u y + Λb y (· - y))` is harmonic on
  `closedBall x (h / (2 K))` and bounded there by `A (2h)^{1+α} ≤ 4 A h^{1+α}`. The gradient
  estimate gives `‖Du(x) - Λb y‖ ≤ 8 C K A h^α`. For `d = ‖q - x‖ ≤ h / (4 K)` the harmonic
  Taylor bound gives the expansion at `x`; for larger `d`, `h < 4 K d` and the expansion at `x`
  follows from those at `y` for `q` and `x`, plus the slope difference.
* Deep inside (`h > r₀ / 4`): `u - u x` is harmonic on `closedBall x (r₀ / (8 K))` and bounded
  by `O`, so the gradient and Taylor estimates apply on `ball x ρ₀`.
* On the graph the expansion is the hypothesis. The corkscrew balls are
  `ball_subset_supergraph_inter_ball`. Then `LinApproxOn.fderivWithin_holder` applies.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §2.7 and §8.11.
-/

open InnerProductSpace Metric Set Filter Topology
open scoped NNReal
open Laplacian

@[expose] public noncomputable section

namespace BasicElliptic.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Auxiliary facts -/

/-- Affine functions are harmonic. -/
theorem harmonicAt_affine (c : ℝ) (ℓ : E →L[ℝ] ℝ) (y x : E) :
    HarmonicAt (fun z ↦ c + ℓ (z - y)) x := by
  have hfun : (fun z ↦ c + ℓ (z - y)) = fun z ↦ (c - ℓ y) + ℓ z := by
    funext z; rw [map_sub]; ring
  have hΔ : Δ (fun z ↦ (c - ℓ y) + ℓ z) = 0 := by
    have hd : fderiv ℝ (fun z ↦ (c - ℓ y) + ℓ z) = fun _ ↦ ℓ := by
      funext z; rw [fderiv_const_add, ContinuousLinearMap.fderiv]
    funext z
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [iteratedFDeriv_two_apply, hd]
  rw [hfun]
  exact ⟨(contDiff_const.add ℓ.contDiff).contDiffAt, Eventually.of_forall fun z ↦ by rw [hΔ]⟩

/-- `h^{1+a} (d/h)^2 ≤ d^{1+a}` for `0 ≤ d ≤ h`, `0 ≤ a ≤ 1`. -/
theorem rpow_mul_div_sq_le {d h a : ℝ} (hd : 0 ≤ d) (hdh : d ≤ h) (hh : 0 < h) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : h ^ (1 + a) * (d / h) ^ 2 ≤ d ^ (1 + a) := by
  have ht0 : 0 ≤ d / h := by positivity
  have ht1 : d / h ≤ 1 := (div_le_one hh).2 hdh
  have h2 : (d / h) ^ 2 ≤ (d / h) ^ (1 + a) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by linarith) (by push_cast; linarith)
  calc h ^ (1 + a) * (d / h) ^ 2 ≤ h ^ (1 + a) * (d / h) ^ (1 + a) := by gcongr
    _ = d ^ (1 + a) := by
      rw [← Real.mul_rpow hh.le ht0, mul_div_cancel₀ _ hh.ne']

/-- `(c t)^{1+a} ≤ c² t^{1+a}` for `c ≥ 1`, `t ≥ 0`, `0 ≤ a ≤ 1`. -/
theorem rpow_one_add_mul_le {c t a : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (ha1 : a ≤ 1) :
    (c * t) ^ (1 + a) ≤ c ^ 2 * t ^ (1 + a) := by
  rw [Real.mul_rpow (by linarith) ht]
  gcongr
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hc (by push_cast; linarith)

/-- `(c t)^a ≤ c t^a` for `c ≥ 1`, `t ≥ 0`, `0 ≤ a ≤ 1`. -/
theorem rpow_mul_le_mul {c t a : ℝ} (hc : 1 ≤ c) (ht : 0 ≤ t) (ha1 : a ≤ 1) :
    (c * t) ^ a ≤ c * t ^ a := by
  rw [Real.mul_rpow (by linarith) ht]
  gcongr
  calc c ^ a ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc ha1
    _ = c := Real.rpow_one c

/-! ### The constant and the slope field -/

variable (E) in
/-- The constant `64 C_T + 32 C_G + 41` of the gluing estimates, built from the harmonic Taylor
constant `C_T` (`harmonic_taylor_le`) and the gradient constant `C_G`
(`exists_norm_fderiv_le_div_of_harmonic`). -/
def glueConst : ℝ :=
  64 * (harmonic_taylor_le E).choose + 32 * (exists_norm_fderiv_le_div_of_harmonic E).choose + 41

/-- The slope field: the boundary slope `Λb p` on the graph, `fderiv ℝ u p` elsewhere. -/
def glueSlope (e : E) (f : E → ℝ) (u : E → ℝ) (Λb : E → E →L[ℝ] ℝ) (p : E) : E →L[ℝ] ℝ :=
  if height e f p = 0 then Λb p else fderiv ℝ u p

variable {e : E} {f : E → ℝ} {L : ℝ} {u : E → ℝ} {Λb : E → E →L[ℝ] ℝ} {x₀ : E}
  {r r₀ A B O a Ct Cg : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The foot of a point `x ∈ closedBall x₀ (r / 2)` at height `0 ≤ h ≤ r₀ / 4 ≤ r / 32` is a
graph point of `closedBall x₀ (3 r / 4)`. -/
theorem foot_mem_graph_inter_closedBall (he : ‖e‖ = 1) {x : E} (hx : x ∈ closedBall x₀ (r / 2))
    (hh0 : 0 ≤ height e f x) (hh : height e f x ≤ r₀ / 4) (hr₀r : r₀ ≤ r / 8) :
    foot e f x ∈ graph e f ∩ closedBall x₀ (3 * r / 4) := by
  refine ⟨foot_mem_graph he x, mem_closedBall.2 ?_⟩
  have := dist_triangle (foot e f x) x x₀
  rw [dist_comm (foot e f x) x, dist_eq_norm x, norm_sub_foot he, abs_of_nonneg hh0] at this
  linarith [mem_closedBall.1 hx]

/-! ### Near the graph -/

/-- **Interior expansion near the graph.** At a point `x` of height `0 < h ≤ r₀ / 4`, with
foot `y`, `‖Du(x) - Λb y‖ ≤ 8 C_G K A h^a` and `u` has a first-order expansion at `x` with
constant `(16 C_T + 32 C_G + 41) K² A` on the closed supergraph within distance `r₀ / 2`. -/
theorem near_bounds (hCt : 0 ≤ Ct) (hCg : 0 ≤ Cg)
    (hT : ∀ (w : E → ℝ) (x : E) (R ρ M : ℝ), 0 < R → ρ ≤ R / 2 →
      HarmonicOnNhd w (closedBall x R) → (∀ y ∈ closedBall x R, |w y| ≤ M) →
      ∀ y ∈ closedBall x ρ, |w y - w x - fderiv ℝ w x (y - x)| ≤ Ct * M * (ρ / R) ^ 2)
    (hG : ∀ (w : E → ℝ) (x : E) (R M : ℝ), 0 < R → HarmonicOnNhd w (closedBall x R) →
      (∀ y ∈ closedBall x R, |w y| ≤ M) → ‖fderiv ℝ w x‖ ≤ Cg * M / R)
    (he : ‖e‖ = 1) (hf : Differentiable ℝ f) (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L)
    (hu : HarmonicOnNhd u (supergraph e f ∩ ball x₀ r)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hA : 0 ≤ A) (hr₀r : r₀ ≤ r / 8)
    (hbdry : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4),
      ∀ z ∈ closure (supergraph e f) ∩ ball y r₀,
        |u z - u y - Λb y (z - y)| ≤ A * ‖z - y‖ ^ (1 + a))
    {x : E} (hx : x ∈ closedBall x₀ (r / 2)) (hh0 : 0 < height e f x)
    (hh : height e f x ≤ r₀ / 4) :
    ‖fderiv ℝ u x - Λb (foot e f x)‖ ≤ 8 * Cg * (1 + L) * A * height e f x ^ a ∧
      ∀ q ∈ closure (supergraph e f), ‖q - x‖ < r₀ / 2 →
        |u q - u x - fderiv ℝ u x (q - x)| ≤
          (16 * Ct + 32 * Cg + 41) * (1 + L) ^ 2 * A * ‖q - x‖ ^ (1 + a) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hK : 1 ≤ 1 + L := by linarith
  set h := height e f x with hhdef
  set y := foot e f x with hydef
  set ℓ := Λb y with hℓ
  have hxy : ‖x - y‖ = h := by rw [norm_sub_foot he, abs_of_pos hh0]
  have hx₀ := mem_closedBall.1 hx
  have hy : y ∈ graph e f ∩ closedBall x₀ (3 * r / 4) :=
    foot_mem_graph_inter_closedBall he hx hh0.le hh hr₀r
  have hexp : ∀ z ∈ closure (supergraph e f), ‖z - y‖ < r₀ →
      |u z - u y - ℓ (z - y)| ≤ A * ‖z - y‖ ^ (1 + a) := fun z hz hzy ↦
    hbdry y hy z ⟨hz, by rw [mem_ball, dist_eq_norm]; exact hzy⟩
  set R := h / (2 * (1 + L)) with hRdef
  have hR : 0 < R := by positivity
  have hRh : R ≤ h / 2 := div_le_div_of_nonneg_left hh0.le (by norm_num) (by linarith)
  have hball : closedBall x R ⊆ supergraph e f ∩ ball x₀ r := by
    intro z hz
    have hz' := mem_closedBall.1 hz
    refine ⟨ball_subset_supergraph he hf hL x (mem_ball.2 (hz'.trans_lt ?_)), ?_⟩
    · rw [hRdef, ← hhdef]
      exact div_lt_div_of_pos_left hh0 (by linarith) (by linarith)
    · rw [mem_ball]
      linarith [dist_triangle z x x₀]
  set w : E → ℝ := fun z ↦ u z - (u y + ℓ (z - y)) with hwdef
  have hw : HarmonicOnNhd w (closedBall x R) := fun z hz ↦
    (hu z (hball hz)).sub (harmonicAt_affine _ ℓ y z)
  have hwM : ∀ z ∈ closedBall x R, |w z| ≤ 4 * A * h ^ (1 + a) := by
    intro z hz
    have hz' : ‖z - x‖ ≤ R := by rw [← dist_eq_norm]; exact mem_closedBall.1 hz
    have hzy : ‖z - y‖ ≤ 2 * h := by
      calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
        _ ≤ 2 * h := by linarith
    have := hexp z (subset_closure (hball hz).1) (by linarith)
    calc |w z| = |u z - u y - ℓ (z - y)| := by rw [hwdef]; ring_nf
      _ ≤ A * ‖z - y‖ ^ (1 + a) := this
      _ ≤ A * (2 * h) ^ (1 + a) := by gcongr
      _ ≤ A * (2 ^ 2 * h ^ (1 + a)) := by
          gcongr; exact rpow_one_add_mul_le (by norm_num) hh0.le ha1
      _ = 4 * A * h ^ (1 + a) := by ring
  have hdu : DifferentiableAt ℝ u x :=
    (hu x (hball (mem_closedBall_self hR.le))).1.differentiableAt (by norm_num)
  have hDw : fderiv ℝ w x = fderiv ℝ u x - ℓ := by
    have : HasFDerivAt (fun z ↦ u y + ℓ (z - y)) ℓ x := by
      have h1 := (ℓ.hasFDerivAt (x := x - y)).comp x ((hasFDerivAt_id x).sub_const y)
      simpa using h1.const_add (u y)
    exact (hdu.hasFDerivAt.sub this).fderiv
  have hhpow : h ^ (1 + a) = h * h ^ a := by
    rw [Real.rpow_add hh0, Real.rpow_one]
  have hgrad : ‖fderiv ℝ u x - ℓ‖ ≤ 8 * Cg * (1 + L) * A * h ^ a := by
    have := hG w x R _ hR hw hwM
    rw [hDw] at this
    refine this.trans (le_of_eq ?_)
    rw [hRdef, hhpow]
    field_simp
    ring
  refine ⟨hgrad, fun q hq hqx ↦ ?_⟩
  set d := ‖q - x‖ with hddef
  have hd0 : 0 ≤ d := norm_nonneg _
  have hKd : 0 ≤ (1 + L) ^ 2 * A * d ^ (1 + a) := by positivity
  have hid : u q - u x - fderiv ℝ u x (q - x) =
      (u q - u y - ℓ (q - y)) - (u x - u y - ℓ (x - y)) - (fderiv ℝ u x - ℓ) (q - x) := by
    simp only [sub_apply, map_sub]; ring
  rcases le_or_gt d (R / 2) with hdR | hdR
  · -- Taylor regime
    have hT' := hT w x R d _ hR hdR hw hwM q (by rw [mem_closedBall, dist_eq_norm])
    have hlhs : w q - w x - fderiv ℝ w x (q - x) = u q - u x - fderiv ℝ u x (q - x) := by
      rw [hDw, hid, hwdef]; simp only [sub_apply, map_sub]; ring
    rw [hlhs] at hT'
    have hdh : d ≤ h := by linarith
    have hP := rpow_mul_div_sq_le hd0 hdh hh0 ha0 ha1
    have hrw : Ct * (4 * A * h ^ (1 + a)) * (d / R) ^ 2 =
        16 * Ct * (1 + L) ^ 2 * A * (h ^ (1 + a) * (d / h) ^ 2) := by
      rw [hRdef]; field_simp; ring
    rw [hrw] at hT'
    refine hT'.trans ?_
    calc 16 * Ct * (1 + L) ^ 2 * A * (h ^ (1 + a) * (d / h) ^ 2)
        ≤ 16 * Ct * (1 + L) ^ 2 * A * d ^ (1 + a) := by gcongr
      _ ≤ _ := by nlinarith
  · -- far regime: use the boundary expansion at `y` for `q` and for `x`
    have h4 : h < 4 * (1 + L) * d := by
      rw [hRdef] at hdR
      rw [div_div, div_lt_iff₀ (by positivity)] at hdR
      linarith
    have hqy : ‖q - y‖ ≤ 5 * (1 + L) * d := by
      calc ‖q - y‖ = ‖(q - x) + (x - y)‖ := by congr 1; abel
        _ ≤ ‖q - x‖ + ‖x - y‖ := norm_add_le _ _
        _ ≤ 5 * (1 + L) * d := by nlinarith
    have hqy' : ‖q - y‖ < r₀ := by
      calc ‖q - y‖ = ‖(q - x) + (x - y)‖ := by congr 1; abel
        _ ≤ ‖q - x‖ + ‖x - y‖ := norm_add_le _ _
        _ < r₀ := by linarith
    have e1 : |u q - u y - ℓ (q - y)| ≤ 25 * (1 + L) ^ 2 * A * d ^ (1 + a) := by
      refine (hexp q hq hqy').trans ?_
      calc A * ‖q - y‖ ^ (1 + a) ≤ A * (5 * (1 + L) * d) ^ (1 + a) := by gcongr
        _ ≤ A * ((5 * (1 + L)) ^ 2 * d ^ (1 + a)) := by
            gcongr; exact rpow_one_add_mul_le (by linarith) hd0 ha1
        _ = 25 * (1 + L) ^ 2 * A * d ^ (1 + a) := by ring
    have e2 : |u x - u y - ℓ (x - y)| ≤ 16 * (1 + L) ^ 2 * A * d ^ (1 + a) := by
      refine (hexp x (subset_closure (hball (mem_closedBall_self hR.le)).1)
        (by linarith)).trans ?_
      rw [hxy]
      calc A * h ^ (1 + a) ≤ A * (4 * (1 + L) * d) ^ (1 + a) := by gcongr
        _ ≤ A * ((4 * (1 + L)) ^ 2 * d ^ (1 + a)) := by
            gcongr; exact rpow_one_add_mul_le (by linarith) hd0 ha1
        _ = 16 * (1 + L) ^ 2 * A * d ^ (1 + a) := by ring
    have e3 : |(fderiv ℝ u x - ℓ) (q - x)| ≤ 32 * Cg * (1 + L) ^ 2 * A * d ^ (1 + a) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ u x - ℓ).le_opNorm _).trans ?_
      rw [← hddef]
      have hha : h ^ a ≤ 4 * (1 + L) * d ^ a :=
        (Real.rpow_le_rpow hh0.le h4.le ha0).trans (rpow_mul_le_mul (by linarith) hd0 ha1)
      have hdpow : d ^ (1 + a) = d * d ^ a := by
        rcases hd0.eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
        · rw [Real.rpow_add h0, Real.rpow_one]
      calc ‖fderiv ℝ u x - ℓ‖ * d ≤ 8 * Cg * (1 + L) * A * h ^ a * d := by gcongr
        _ ≤ 8 * Cg * (1 + L) * A * (4 * (1 + L) * d ^ a) * d := by gcongr
        _ = 32 * Cg * (1 + L) ^ 2 * A * d ^ (1 + a) := by rw [hdpow]; ring
    rw [hid]
    calc _ ≤ |u q - u y - ℓ (q - y) - (u x - u y - ℓ (x - y))| +
          |(fderiv ℝ u x - ℓ) (q - x)| := abs_sub _ _
      _ ≤ |u q - u y - ℓ (q - y)| + |u x - u y - ℓ (x - y)| +
          |(fderiv ℝ u x - ℓ) (q - x)| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by nlinarith

/-! ### Deep inside -/

/-- **Deep interior expansion.** At a point `x ∈ closedBall x₀ (r / 2)` of height `> r₀ / 4`,
`‖Du(x)‖ ≤ 8 C_G K O / r₀` and `u` has a first-order expansion at `x` with constant
`64 C_T K² O / r₀^{1+a}` on `ball x (r₀ / (16 K))`. -/
theorem deep_bounds
    (hT : ∀ (w : E → ℝ) (x : E) (R ρ M : ℝ), 0 < R → ρ ≤ R / 2 →
      HarmonicOnNhd w (closedBall x R) → (∀ y ∈ closedBall x R, |w y| ≤ M) →
      ∀ y ∈ closedBall x ρ, |w y - w x - fderiv ℝ w x (y - x)| ≤ Ct * M * (ρ / R) ^ 2)
    (hG : ∀ (w : E → ℝ) (x : E) (R M : ℝ), 0 < R → HarmonicOnNhd w (closedBall x R) →
      (∀ y ∈ closedBall x R, |w y| ≤ M) → ‖fderiv ℝ w x‖ ≤ Cg * M / R)
    (hCt : 0 ≤ Ct) (he : ‖e‖ = 1) (hf : Differentiable ℝ f) (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L)
    (hu : HarmonicOnNhd u (supergraph e f ∩ ball x₀ r)) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r / 8) (hO0 : 0 ≤ O)
    (hO : ∀ z ∈ closure (supergraph e f) ∩ ball x₀ r, ∀ w ∈ closure (supergraph e f) ∩ ball x₀ r,
      |u z - u w| ≤ O)
    {x : E} (hx : x ∈ closedBall x₀ (r / 2)) (hh : r₀ / 4 < height e f x) :
    ‖fderiv ℝ u x‖ ≤ 8 * Cg * (1 + L) * O / r₀ ∧
      ∀ q, ‖q - x‖ < r₀ / (16 * (1 + L)) →
        |u q - u x - fderiv ℝ u x (q - x)| ≤
          64 * Ct * (1 + L) ^ 2 * O / r₀ ^ (1 + a) * ‖q - x‖ ^ (1 + a) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hK : 1 ≤ 1 + L := by linarith
  set R := r₀ / (8 * (1 + L)) with hRdef
  have hR : 0 < R := by positivity
  have hRK : R * (1 + L) = r₀ / 8 := by rw [hRdef]; field_simp
  have hR8 : R ≤ r₀ / 8 := div_le_div_of_nonneg_left hr₀.le (by norm_num) (by linarith)
  have hball : closedBall x R ⊆ supergraph e f ∩ ball x₀ r := by
    intro z hz
    have hz' := mem_closedBall.1 hz
    refine ⟨ball_subset_supergraph he hf hL x (mem_ball.2 (hz'.trans_lt ?_)), ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [mem_ball]
      linarith [dist_triangle z x x₀, mem_closedBall.1 hx]
  have hT' : ∀ z ∈ closedBall x R, z ∈ closure (supergraph e f) ∩ ball x₀ r := fun z hz ↦
    ⟨subset_closure (hball hz).1, (hball hz).2⟩
  have hxT := hT' x (mem_closedBall_self hR.le)
  set w : E → ℝ := fun z ↦ u z - u x with hwdef
  have hw : HarmonicOnNhd w (closedBall x R) := fun z hz ↦
    (hu z (hball hz)).sub (harmonicAt_const _)
  have hwM : ∀ z ∈ closedBall x R, |w z| ≤ O := fun z hz ↦ hO z (hT' z hz) x hxT
  have hDw : fderiv ℝ w x = fderiv ℝ u x := fderiv_sub_const _
  refine ⟨?_, fun q hq ↦ ?_⟩
  · have := hG w x R O hR hw hwM
    rw [hDw] at this
    refine this.trans (le_of_eq ?_)
    rw [hRdef]; field_simp
  set d := ‖q - x‖ with hddef
  have hd0 : 0 ≤ d := norm_nonneg _
  have hdR : d ≤ R / 2 := by
    have : R / 2 = r₀ / (16 * (1 + L)) := by rw [hRdef]; field_simp; ring
    linarith
  have hT'' := hT w x R d O hR hdR hw hwM q (by rw [mem_closedBall, dist_eq_norm])
  have hlhs : w q - w x - fderiv ℝ w x (q - x) = u q - u x - fderiv ℝ u x (q - x) := by
    rw [hDw, hwdef]; ring
  rw [hlhs] at hT''
  refine hT''.trans ?_
  have ht0 : 0 ≤ d / R := by positivity
  have ht1 : d / R ≤ 1 := (div_le_one hR).2 (by linarith)
  have h2 : (d / R) ^ 2 ≤ (d / R) ^ (1 + a) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 (by linarith) (by push_cast; linarith)
  have hdR' : d / R = 8 * (1 + L) * (d / r₀) := by rw [hRdef]; field_simp
  have h3 : (d / R) ^ (1 + a) ≤ (8 * (1 + L)) ^ 2 * (d ^ (1 + a) / r₀ ^ (1 + a)) := by
    rw [hdR', ← Real.div_rpow hd0 hr₀.le]
    exact rpow_one_add_mul_le (by linarith) (by positivity) ha1
  calc Ct * O * (d / R) ^ 2 ≤ Ct * O * ((8 * (1 + L)) ^ 2 * (d ^ (1 + a) / r₀ ^ (1 + a))) := by
        gcongr; exact h2.trans h3
    _ = _ := by ring

/-! ### The constant -/

variable (E) in
/-- The gluing constant is `64 C_T + 32 C_G + 41` for a harmonic Taylor constant `C_T` and a
gradient constant `C_G`. -/
theorem glueConst_spec : ∃ Ct Cg : ℝ, 0 ≤ Ct ∧ 0 ≤ Cg ∧ glueConst E = 64 * Ct + 32 * Cg + 41 ∧
    (∀ (w : E → ℝ) (x : E) (R ρ M : ℝ), 0 < R → ρ ≤ R / 2 →
      HarmonicOnNhd w (closedBall x R) → (∀ y ∈ closedBall x R, |w y| ≤ M) →
      ∀ y ∈ closedBall x ρ, |w y - w x - fderiv ℝ w x (y - x)| ≤ Ct * M * (ρ / R) ^ 2) ∧
    (∀ (w : E → ℝ) (x : E) (R M : ℝ), 0 < R → HarmonicOnNhd w (closedBall x R) →
      (∀ y ∈ closedBall x R, |w y| ≤ M) → ‖fderiv ℝ w x‖ ≤ Cg * M / R) := by
  obtain ⟨hCt, hT⟩ := (harmonic_taylor_le E).choose_spec
  obtain ⟨hCg, hG⟩ := (exists_norm_fderiv_le_div_of_harmonic E).choose_spec
  exact ⟨_, _, hCt, hCg, rfl, fun w x R ρ M h1 h2 h3 h4 y hy ↦ (hT w x R ρ M h1 h2 h3 h4 y hy).2.1,
    hG⟩

variable (E) in
/-- The gluing constant is nonnegative. -/
theorem glueConst_nonneg : 0 ≤ glueConst E := by
  obtain ⟨Ct, Cg, hCt, hCg, hC, -⟩ := glueConst_spec E
  rw [hC]; positivity

/-! ### Assembly -/

variable {α : ℝ≥0}

/-- **First-order expansions on the closed region.** Boundary expansions at graph points give
`LinApproxOn α (C₀ K² (A + O / r₀^{1+α})) (r₀ / (16 K)) u (glueSlope e f u Λb) S T`. -/
theorem linApproxOn_glue (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (hu : HarmonicOnNhd u (supergraph e f ∩ ball x₀ r))
    (hα1 : α ≤ 1) (hA : 0 ≤ A) (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r / 8) (hO0 : 0 ≤ O)
    (hO : ∀ z ∈ closure (supergraph e f) ∩ ball x₀ r, ∀ w ∈ closure (supergraph e f) ∩ ball x₀ r,
      |u z - u w| ≤ O)
    (hbdry : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4),
      ∀ z ∈ closure (supergraph e f) ∩ ball y r₀,
        |u z - u y - Λb y (z - y)| ≤ A * ‖z - y‖ ^ (1 + (α : ℝ))) :
    LinApproxOn α (glueConst E * (1 + L) ^ 2 * (A + O / r₀ ^ (1 + (α : ℝ))))
      (r₀ / (16 * (1 + L))) u (glueSlope e f u Λb)
      (closure (supergraph e f) ∩ closedBall x₀ (r / 2))
      (closure (supergraph e f) ∩ ball x₀ r) := by
  obtain ⟨Ct, Cg, hCt, hCg, hC, hT, hG⟩ := glueConst_spec E
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have ha0 : (0 : ℝ) ≤ α := α.coe_nonneg
  have ha1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  intro p hp q hq hpq
  have hρ : r₀ / (16 * (1 + L)) ≤ r₀ / 16 :=
    div_le_div_of_nonneg_left hr₀.le (by norm_num) (by linarith)
  have hp0 := (mem_closure_supergraph_iff he hf.continuous).1 hp.1
  have hD : 0 ≤ ‖q - p‖ ^ (1 + (α : ℝ)) := by positivity
  have hO' : 0 ≤ O / r₀ ^ (1 + (α : ℝ)) := by positivity
  have hX : 0 ≤ (1 + L) ^ 2 * (O / r₀ ^ (1 + (α : ℝ))) * ‖q - p‖ ^ (1 + (α : ℝ)) := by
    positivity
  have hY : 0 ≤ (1 + L) ^ 2 * A * ‖q - p‖ ^ (1 + (α : ℝ)) := by positivity
  rw [hC]
  rcases hp0.eq_or_lt with h0 | h0
  · simp only [glueSlope, h0.symm, ↓reduceIte]
    refine (hbdry p ⟨h0.symm, closedBall_subset_closedBall (by linarith) hp.2⟩ q
      ⟨hq.1, by rw [mem_ball, dist_eq_norm]; linarith⟩).trans ?_
    have hK2 : 1 ≤ (1 + L) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hK2 (mul_nonneg hA hD)]
  simp only [glueSlope, h0.ne', ↓reduceIte]
  rcases le_or_gt (height e f p) (r₀ / 4) with hh | hh
  · refine ((near_bounds hCt hCg hT hG he hf hL hu ha0 ha1 hA hr₀r hbdry hp.2 h0 hh).2 q hq.1
      (by linarith)).trans ?_
    nlinarith
  · refine ((deep_bounds hT hG hCt he hf hL hu ha0 ha1 hr₀ hr₀r hO0 hO hp.2 hh).2 q hpq).trans ?_
    have : 64 * Ct * (1 + L) ^ 2 * O / r₀ ^ (1 + (α : ℝ)) * ‖q - p‖ ^ (1 + (α : ℝ)) =
        64 * Ct * ((1 + L) ^ 2 * (O / r₀ ^ (1 + (α : ℝ))) * ‖q - p‖ ^ (1 + (α : ℝ))) := by ring
    rw [this]
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- **Corkscrew balls.** `CorkscrewIn (1 / (4 K)) (r₀ / (16 K)) S T`. -/
theorem corkscrewIn_glue (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r / 8) :
    CorkscrewIn (1 / (4 * (1 + L))) (r₀ / (16 * (1 + L)))
      (closure (supergraph e f) ∩ closedBall x₀ (r / 2))
      (closure (supergraph e f) ∩ ball x₀ r) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  intro p hp s hs hsρ
  refine ⟨p + (s / 2) • e, ?_⟩
  have hρ : r₀ / (16 * (1 + L)) ≤ r₀ / 16 :=
    div_le_div_of_nonneg_left hr₀.le (by norm_num) (by linarith)
  rw [one_div_mul_eq_div]
  intro z hz
  obtain ⟨h1, h2⟩ := ball_subset_supergraph_inter_ball he hf hL hp.1 hs hz
  refine ⟨⟨subset_closure h1, ?_⟩, h2⟩
  rw [mem_ball]
  linarith [dist_triangle z p x₀, mem_ball.1 h2, mem_closedBall.1 hp.2]

/-- **Slope bound.** On `S`, `‖glueSlope e f u Λb p‖ ≤ B + C₀ K (A r₀^α + O / r₀)`. -/
theorem norm_glueSlope_le (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (hu : HarmonicOnNhd u (supergraph e f ∩ ball x₀ r))
    (hα1 : α ≤ 1) (hA : 0 ≤ A) (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r / 8) (hO0 : 0 ≤ O)
    (hO : ∀ z ∈ closure (supergraph e f) ∩ ball x₀ r, ∀ w ∈ closure (supergraph e f) ∩ ball x₀ r,
      |u z - u w| ≤ O)
    (hbdry : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4),
      ∀ z ∈ closure (supergraph e f) ∩ ball y r₀,
        |u z - u y - Λb y (z - y)| ≤ A * ‖z - y‖ ^ (1 + (α : ℝ)))
    (hslope : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4), ‖Λb y‖ ≤ B) (hB : 0 ≤ B) :
    ∀ p ∈ closure (supergraph e f) ∩ closedBall x₀ (r / 2),
      ‖glueSlope e f u Λb p‖ ≤ B + glueConst E * (1 + L) * (A * r₀ ^ (α : ℝ) + O / r₀) := by
  obtain ⟨Ct, Cg, hCt, hCg, hC, hT, hG⟩ := glueConst_spec E
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have ha0 : (0 : ℝ) ≤ α := α.coe_nonneg
  have ha1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  intro p hp
  have hp0 := (mem_closure_supergraph_iff he hf.continuous).1 hp.1
  have hX : 0 ≤ (1 + L) * (A * r₀ ^ (α : ℝ)) := by positivity
  have hY : 0 ≤ (1 + L) * (O / r₀) := by positivity
  rw [hC]
  rcases hp0.eq_or_lt with h0 | h0
  · simp only [glueSlope, h0.symm, ↓reduceIte]
    refine (hslope p ⟨h0.symm, closedBall_subset_closedBall (by linarith) hp.2⟩).trans ?_
    nlinarith
  simp only [glueSlope, h0.ne', ↓reduceIte]
  rcases le_or_gt (height e f p) (r₀ / 4) with hh | hh
  · have h1 := (near_bounds hCt hCg hT hG he hf hL hu ha0 ha1 hA hr₀r hbdry hp.2 h0 hh).1
    have h2 := hslope _ (foot_mem_graph_inter_closedBall he hp.2 h0.le hh hr₀r)
    have h3 : height e f p ^ (α : ℝ) ≤ r₀ ^ (α : ℝ) :=
      Real.rpow_le_rpow h0.le (by linarith) ha0
    have h4 : ‖fderiv ℝ u p‖ ≤ ‖Λb (foot e f p)‖ + ‖fderiv ℝ u p - Λb (foot e f p)‖ := by
      simpa using norm_add_le (Λb (foot e f p)) (fderiv ℝ u p - Λb (foot e f p))
    have h5 : 8 * Cg * (1 + L) * A * height e f p ^ (α : ℝ) ≤
        8 * Cg * ((1 + L) * (A * r₀ ^ (α : ℝ))) := by
      rw [show 8 * Cg * ((1 + L) * (A * r₀ ^ (α : ℝ))) =
        8 * Cg * (1 + L) * A * r₀ ^ (α : ℝ) by ring]
      gcongr
    nlinarith
  · have h1 := (deep_bounds hT hG hCt he hf hL hu ha0 ha1 hr₀ hr₀r hO0 hO hp.2 hh).1
    have : 8 * Cg * (1 + L) * O / r₀ = 8 * Cg * ((1 + L) * (O / r₀)) := by ring
    rw [this] at h1
    nlinarith

/-- **`C^{1,α}` up to the graph from boundary expansions.** With `K = 1 + L`,
`A' = C₀ K² (A + O / r₀^{1+α})`, `B' = B + C₀ K (A r₀^α + O / r₀)`, `ρ₀ = r₀ / (16 K)` and
`κ = 1 / (4 K)`: on `S = closure (supergraph e f) ∩ closedBall x₀ (r / 2)`, `u` has
within-`T` derivative `glueSlope e f u Λb p` (`T = closure (supergraph e f) ∩ ball x₀ r`),
`fderivWithin ℝ u T` is `α`-Hölder with constant `linApproxHolderConst α A' B' ρ₀ κ`, continuous,
and bounded by `B'`. -/
theorem c1Holder_of_boundary_expansions (he : ‖e‖ = 1) (hf : Differentiable ℝ f)
    (hL : ∀ y, ‖fderiv ℝ f y‖ ≤ L) (hu : HarmonicOnNhd u (supergraph e f ∩ ball x₀ r))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hA : 0 ≤ A) (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r / 8) (hO0 : 0 ≤ O)
    (hO : ∀ z ∈ closure (supergraph e f) ∩ ball x₀ r, ∀ w ∈ closure (supergraph e f) ∩ ball x₀ r,
      |u z - u w| ≤ O)
    (hbdry : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4),
      ∀ z ∈ closure (supergraph e f) ∩ ball y r₀,
        |u z - u y - Λb y (z - y)| ≤ A * ‖z - y‖ ^ (1 + (α : ℝ)))
    (hslope : ∀ y ∈ graph e f ∩ closedBall x₀ (3 * r / 4), ‖Λb y‖ ≤ B) (hB : 0 ≤ B) :
    let S := closure (supergraph e f) ∩ closedBall x₀ (r / 2)
    let T := closure (supergraph e f) ∩ ball x₀ r
    let A' := glueConst E * (1 + L) ^ 2 * (A + O / r₀ ^ (1 + (α : ℝ)))
    let B' := B + glueConst E * (1 + L) * (A * r₀ ^ (α : ℝ) + O / r₀)
    let H := linApproxHolderConst α A' B' (r₀ / (16 * (1 + L))) (1 / (4 * (1 + L)))
    (∀ p ∈ S, HasFDerivWithinAt u (glueSlope e f u Λb p) T p) ∧
      EqOn (fderivWithin ℝ u T) (glueSlope e f u Λb) S ∧
      HolderOnWith (Real.toNNReal H) α (fderivWithin ℝ u T) S ∧
      holderSeminormOn α (fderivWithin ℝ u T) S ≤ H ∧
      ContinuousOn (fderivWithin ℝ u T) S ∧
      ∀ p ∈ S, ‖fderivWithin ℝ u T p‖ ≤ B' := by
  intro S T A' B' H
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hA' : 0 ≤ A' := by have := glueConst_nonneg E; positivity
  have hslope' := norm_glueSlope_le he hf hL hu hα1 hA hr₀ hr₀r hO0 hO hbdry hslope hB
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    (linApproxOn_glue he hf hL hu hα1 hA hr₀ hr₀r hO0 hO hbdry).fderivWithin_holder
      (corkscrewIn_glue he hf hL hr₀ hr₀r) hα0 hα1 (by positivity) hA' (by positivity) hslope'
  exact ⟨h1, h2, h3, h4, h5, fun p hp ↦ by rw [h2 hp]; exact hslope' p hp⟩

end BasicElliptic.Graph
