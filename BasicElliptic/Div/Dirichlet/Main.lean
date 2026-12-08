/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Statements.DivDirichlet
public import BasicElliptic.Div.Dirichlet.Decay
import BasicElliptic.Div.Dirichlet.Basic
import BasicElliptic.Div.Boundary.Main
import BasicElliptic.Div.Boundary.Geometry
import BasicElliptic.Holder.Algebra
import BasicElliptic.Common.WithinDeriv

/-!
# Dirichlet flat-boundary `C^{1,α}` regularity in divergence form

`Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution` and
`Div.c1Holder_halfBall_dirichlet_estimate` prove `Div.C1HolderHalfBallDirichletStatement` and
`Div.C1HolderHalfBallDirichletEstimateStatement`: a Dirichlet weak solution of
`-div (a ∇w - G) = f` on `B_r⁺ = halfBall ν x r` with `w = g` on the flat part, `a` uniformly
elliptic (not necessarily symmetric) and `C^α`, `G ∈ C^α`, `f` bounded and `g ∈ C^{1,α}`, is
`C^{1,α}` on `B_{r/2}⁺`, with the scaled estimate
`r |∇w(x)| + r^{1+α} [∇w]_{α, B_{r/2}⁺}
  ≤ C (osc w + r^{1+α} [G]_α + r^{1+α} [∇g]_α + r ‖∇g‖_∞ + r² ‖f‖_∞)`.

## Proof

Data reduction. `w - g` solves the problem with datum `0` and field
`G - a ∇g` (`Div.IsDirichletSolOn.sub`); subtracting the constant `(G - a ∇g)(p₀)`, `p₀` the foot
of the centre in `B_r⁺`, keeps the identity (`Div.IsDirichletSolOn.sub_const`). The new field
`G'` satisfies `[G']_α ≤ K' := [G]_α + Λ [∇g]_α + [a]_α ‖∇g‖_∞` and `‖G'‖ ≤ K' (2r)^α` on `B_r⁺`.
The generic theorems `Div.contDiffHolderOn_one_halfBall_of` and `Div.c1Holder_halfBall_estimate_of`
for `Div.dirichletClass` (flat decay `Div.exists_flatDecay_dirichletClass`) apply to `w - g`.
Then `∇g` is added back: `osc (w - g) ≤ osc w + 2 r ‖∇g‖_∞`, `|∇w(x)| ≤ |∇(w - g)(x)| + ‖∇g‖_∞`,
`[∇w]_α ≤ [∇(w - g)]_α + [∇g]_α`, and `r^{1+α} [a]_α ‖∇g‖_∞ ≤ K r ‖∇g‖_∞`.

## References

* [GM] M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, 2nd ed., Edizioni della Normale, Pisa, 2012.
* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001.
-/

open MeasureTheory Metric Set Filter RealInnerProductSpace InnerProductSpace Module
open scoped Gradient NNReal

public section

namespace BasicElliptic

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Div

variable {E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An oscillation bound from a bound on all differences. -/
private theorem regionOsc_le_of_forall_sub_le {X : Type*} {f : X → ℝ} {s : Set X}
    (hs : s.Nonempty) {c : ℝ} (h : ∀ p ∈ s, ∀ q ∈ s, f p - f q ≤ c) : regionOsc f s ≤ c := by
  rw [regionOsc_def]
  have : sSup (f '' s) ≤ sInf (f '' s) + c := by
    refine csSup_le (hs.image f) ?_
    rintro _ ⟨p, hp, rfl⟩
    have : f p - c ≤ sInf (f '' s) :=
      le_csInf (hs.image f) (by rintro _ ⟨q, hq, rfl⟩; linarith [h p hp q hq])
    linarith
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The foot `x - min ⟪x, ν⟫ 0 • ν` of the centre lies in the half ball. -/
private theorem foot_mem_halfBall {ν x : E} {r : ℝ} (hν : ‖ν‖ = 1) (hr : 0 < r)
    (hx : -r < ⟪x, ν⟫) : x - min ⟪x, ν⟫ 0 • ν ∈ halfBall ν x r := by
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hν,
      mul_one, Real.norm_eq_abs, abs_of_nonpos (min_le_right _ _)]
    have := min_le_left ⟪x, ν⟫ 0
    have : -r < min ⟪x, ν⟫ 0 := lt_min hx (by linarith)
    linarith
  · rw [mem_halfSpace, inner_sub_left, real_inner_smul_left,
      real_inner_self_of_norm_eq_one hν, mul_one]
    linarith [min_le_left ⟪x, ν⟫ 0]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The reduced field `G - a ∇g` is Hölder with constant `[G]_α + Λ [∇g]_α + [a]_α ‖∇g‖_∞`. -/
private theorem dist_reducedField_le {s : Set E} {α : ℝ≥0} {lam Λ Mg : ℝ} {Ka KG Kg : ℝ≥0}
    {a : E → E →L[ℝ] E} {G : E → E} {g : E → ℝ} (hell : IsUniformlyElliptic lam Λ a s)
    (ha : HolderOnWith Ka α a s) (hG : HolderOnWith KG α G s)
    (hKg : HolderOnWith Kg α (fderivWithin ℝ g s) s)
    (hMg : ∀ y ∈ s, ‖fderivWithin ℝ g s y‖ ≤ Mg) {p q : E} (hp : p ∈ s) (hq : q ∈ s) :
    dist (G p - a p (gradientWithin g s p)) (G q - a q (gradientWithin g s q)) ≤
      (KG + Λ * Kg + Ka * Mg) * dist p q ^ (α : ℝ) := by
  have h1 := hG.dist_le hp hq
  have h2 := ha.dist_le hp hq
  have h3 := hKg.dist_le hp hq
  rw [dist_fderivWithin_eq_dist_gradientWithin, dist_eq_norm] at h3
  rw [dist_eq_norm] at h1 h2 ⊢
  have hΛ := (hell p hp).2
  have hgq : ‖gradientWithin g s q‖ ≤ Mg := by
    rw [← norm_fderivWithin_eq_norm_gradientWithin]; exact hMg q hq
  set u := gradientWithin g s p - gradientWithin g s q
  have e : G p - a p (gradientWithin g s p) - (G q - a q (gradientWithin g s q)) =
      (G p - G q) - (a p u + (a p - a q) (gradientWithin g s q)) := by
    simp only [u, map_sub, sub_apply]; abel
  rw [e]
  have k1 := (a p).le_opNorm u
  have k2 := (a p - a q).le_opNorm (gradientWithin g s q)
  have hd : 0 ≤ dist p q ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  have k3 : ‖a p‖ * ‖u‖ ≤ Λ * (Kg * dist p q ^ (α : ℝ)) :=
    mul_le_mul hΛ h3 (norm_nonneg _) ((norm_nonneg _).trans hΛ)
  have k4 : ‖a p - a q‖ * ‖gradientWithin g s q‖ ≤ (Ka * dist p q ^ (α : ℝ)) * Mg :=
    mul_le_mul h2 hgq (norm_nonneg _) (by positivity)
  have k5 := norm_sub_le (G p - G q) (a p u + (a p - a q) (gradientWithin g s q))
  have k6 := norm_add_le (a p u) ((a p - a q) (gradientWithin g s q))
  nlinarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- `osc (w - g) ≤ osc w + 2 r ‖∇g‖_∞` on a half ball. -/
private theorem regionOsc_sub_le {ν x : E} {r Mg : ℝ} {g w : E → ℝ} (hν : ‖ν‖ = 1) (hr : 0 < r)
    (hx : -r < ⟪x, ν⟫) (hw : ContinuousOn w (halfBall ν x r))
    (hg : DifferentiableOn ℝ g (halfBall ν x r))
    (hMg : ∀ y ∈ halfBall ν x r, ‖fderivWithin ℝ g (halfBall ν x r) y‖ ≤ Mg) :
    regionOsc (w - g) (halfBall ν x r) ≤ regionOsc w (halfBall ν x r) + 2 * r * Mg := by
  refine regionOsc_le_of_forall_sub_le ⟨_, foot_mem_halfBall hν hr hx⟩ fun p hp q hq ↦ ?_
  have h1 := abs_sub_le_regionOsc_halfBall hw hp hq
  have h2 := (convex_halfBall ν x r).norm_image_sub_le_of_norm_fderivWithin_le hg hMg hp hq
  have h3 : ‖q - p‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right q p x, mem_closedBall.1 hp.1, mem_closedBall.1 hq.1]
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg p hp)
  have h4 := mul_le_mul_of_nonneg_left h3 hMg0
  rw [Real.norm_eq_abs] at h2
  simp only [Pi.sub_apply]
  linarith [le_abs_self (w p - w q), le_abs_self (g q - g p)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `[Dw]_{α,S} ≤ [D(w - g)]_{α,S} + [Dg]_α` for within-derivatives on `s ⊇ S`. -/
private theorem holderSeminormOn_fderivWithin_le_sub {s S : Set E} (hSs : S ⊆ s)
    (hs : UniqueDiffOn ℝ s) {α : ℝ≥0} {w g : E → ℝ} (hw : DifferentiableOn ℝ w s)
    (hg : DifferentiableOn ℝ g s) {Kg : ℝ≥0} (hKg : HolderOnWith Kg α (fderivWithin ℝ g s) s) :
    holderSeminormOn α (fderivWithin ℝ w s) S ≤
      holderSeminormOn α (fderivWithin ℝ (w - g) s) S + Kg := by
  have hsub : ∀ p ∈ S, fderivWithin ℝ (w - g) s p = fderivWithin ℝ w s p - fderivWithin ℝ g s p :=
    fun p hp ↦ fderivWithin_sub (hs p (hSs hp)) (hw p (hSs hp)) (hg p (hSs hp))
  have hKgS := hKg.mono hSs
  have h0 := holderSeminormOn_nonneg α (fderivWithin ℝ (w - g) s) S
  by_cases htop : eHolderSeminormOn α (fderivWithin ℝ w s) S = ⊤
  · rw [holderSeminormOn, htop, ENNReal.toReal_top]; positivity
  have hfin : eHolderSeminormOn α (fderivWithin ℝ (w - g) s) S ≠ ⊤ := by
    have h := holderOnWith_sub (holderOnWith_eHolderSeminormOn htop) hKgS
    have h' : HolderOnWith ((eHolderSeminormOn α (fderivWithin ℝ w s) S).toNNReal + Kg) α
        (fderivWithin ℝ (w - g) s) S := holderOnWith_iff_dist_le.2 fun p hp q hq ↦ by
      rw [hsub p hp, hsub q hq]; exact h.dist_le hp hq
    exact (eHolderSeminormOn_lt_top_of_holderOnWith h').ne
  refine holderSeminormOn_le_of_dist_le (by positivity) fun p hp q hq ↦ ?_
  have e : ∀ z ∈ S, fderivWithin ℝ w s z = fderivWithin ℝ (w - g) s z + fderivWithin ℝ g s z :=
    fun z hz ↦ by rw [hsub z hz, sub_add_cancel]
  rw [e p hp, e q hq]
  calc _ ≤ dist (fderivWithin ℝ (w - g) s p) (fderivWithin ℝ (w - g) s q) +
        dist (fderivWithin ℝ g s p) (fderivWithin ℝ g s q) := dist_add_add_le _ _ _ _
    _ ≤ holderSeminormOn α (fderivWithin ℝ (w - g) s) S * dist p q ^ (α : ℝ) +
        Kg * dist p q ^ (α : ℝ) :=
      add_le_add (dist_le_holderSeminormOn_mul hfin hp hq) (hKgS.dist_le hp hq)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖Dw(x)‖ ≤ ‖D(w - g)(x)‖ + ‖Dg‖_∞` for within-derivatives on a closed set. -/
private theorem norm_fderivWithin_le_sub {s : Set E} (hs : IsClosed s) (hsu : UniqueDiffOn ℝ s)
    {w g : E → ℝ} (hw : DifferentiableOn ℝ w s) (hg : DifferentiableOn ℝ g s) {Mg : ℝ}
    (hMg0 : 0 ≤ Mg) (hMg : ∀ y ∈ s, ‖fderivWithin ℝ g s y‖ ≤ Mg) (x : E) :
    ‖fderivWithin ℝ w s x‖ ≤ ‖fderivWithin ℝ (w - g) s x‖ + Mg := by
  by_cases hx : x ∈ s
  · rw [fderivWithin_sub (hsu x hx) (hw x hx) (hg x hx)]
    calc ‖fderivWithin ℝ w s x‖ =
          ‖(fderivWithin ℝ w s x - fderivWithin ℝ g s x) + fderivWithin ℝ g s x‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖fderivWithin ℝ w s x - fderivWithin ℝ g s x‖ + ‖fderivWithin ℝ g s x‖ :=
          norm_add_le _ _
      _ ≤ ‖fderivWithin ℝ w s x - fderivWithin ℝ g s x‖ + Mg := by linarith [hMg x hx]
  · rw [fderivWithin_zero_of_notMem_closure (by rwa [hs.closure_eq]), norm_zero]
    positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `C^{1,α}(S)` plus the restriction of `C^{1,α}(s)` to `S ⊆ s`. -/
private theorem contDiffHolderOn_one_add_restrict {α : ℝ≥0} {S s : Set E} (hSs : S ⊆ s)
    (hS : UniqueDiffOn ℝ S) (hs : UniqueDiffOn ℝ s) {u g : E → ℝ}
    (hu : ContDiffHolderOn 1 α u S) (hg : ContDiffHolderOn 1 α g s) :
    ContDiffHolderOn 1 α (fun y ↦ u y + g y) S := by
  have hu1 : ContDiffOn ℝ 1 u S := by exact_mod_cast hu.1
  have hg1 : ContDiffOn ℝ 1 g s := by exact_mod_cast hg.1
  refine ⟨by exact_mod_cast hu1.add (hg1.mono hSs), ?_⟩
  obtain ⟨Cu, hCu⟩ := hu.2
  obtain ⟨Cg, hCg⟩ := hg.2
  refine ⟨Cu + Cg, holderOnWith_iff_dist_le.2 fun y hy y' hy' ↦ ?_⟩
  have hsplit : ∀ z ∈ S, iteratedFDerivWithin ℝ 1 (fun y ↦ u y + g y) S z =
      iteratedFDerivWithin ℝ 1 u S z + iteratedFDerivWithin ℝ 1 g s z := fun z hz ↦ by
    change iteratedFDerivWithin ℝ 1 (u + g) S z = _
    rw [iteratedFDerivWithin_add_apply (hu1 z hz) ((hg1.mono hSs) z hz) hS hz,
      iteratedFDerivWithin_subset hSs hS hs hg1 hz]
  rw [hsplit y hy, hsplit y' hy']
  calc _ ≤ dist (iteratedFDerivWithin ℝ 1 u S y) (iteratedFDerivWithin ℝ 1 u S y') +
        dist (iteratedFDerivWithin ℝ 1 g s y) (iteratedFDerivWithin ℝ 1 g s y') :=
        dist_add_add_le _ _ _ _
    _ ≤ Cu * dist y y' ^ (α : ℝ) + Cg * dist y y' ^ (α : ℝ) :=
        add_le_add (hCu.dist_le hy hy') (hCg.dist_le (hSs hy) (hSs hy'))
    _ = _ := by push_cast; ring

/-- **Data reduction for the flat Dirichlet problem.** A Dirichlet solution `w` with datum
`g ∈ C¹(B_r⁺)` gives the zero-datum solution `w - g` with field
`G' = G - a ∇g - (G - a ∇g)(p₀)` (`p₀` the foot of the centre), which is Hölder with constant
`[G]_α + Λ [∇g]_α + [a]_α ‖∇g‖_∞` and bounded by that constant times `(2r)^α`. -/
private theorem exists_reduced_dirichletClass {α : ℝ≥0} (hα : 0 < α) {ν x : E}
    {r lam Λ Mg : ℝ} {Ka KG Kg : ℝ≥0} {a : E → E →L[ℝ] E} {G : E → E} {f g w : E → ℝ}
    (hν : ‖ν‖ = 1) (hr : 0 < r) (hx : -r < ⟪x, ν⟫)
    (hell : IsUniformlyElliptic lam Λ a (halfBall ν x r))
    (ha : HolderOnWith Ka α a (halfBall ν x r)) (hG : HolderOnWith KG α G (halfBall ν x r))
    (hg : ContDiffOn ℝ 1 g (halfBall ν x r))
    (hKg : HolderOnWith Kg α (fderivWithin ℝ g (halfBall ν x r)) (halfBall ν x r))
    (hMg : ∀ y ∈ halfBall ν x r, ‖fderivWithin ℝ g (halfBall ν x r) y‖ ≤ Mg)
    (hw : IsDirichletSolOn ν a G f g x r w) :
    ∃ G' : E → E, 0 ≤ (KG : ℝ) + Λ * Kg + Ka * Mg ∧
      (dirichletClass E).Sol ν a G' f x r (w - g) ∧
      HolderOnWith (Real.toNNReal ((KG : ℝ) + Λ * Kg + Ka * Mg)) α G' (halfBall ν x r) ∧
      ∀ y ∈ halfBall ν x r, ‖G' y‖ ≤ ((KG : ℝ) + Λ * Kg + Ka * Mg) * (2 * r) ^ (α : ℝ) := by
  set B := halfBall ν x r with hB
  set p₀ := x - min ⟪x, ν⟫ 0 • ν with hp₀def
  have hp₀ : p₀ ∈ B := foot_mem_halfBall hν hr hx
  set H : E → E := fun y ↦ G y - a y (gradientWithin g B y) with hHdef
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hell p₀ hp₀).2
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg p₀ hp₀)
  have hC : 0 ≤ (KG : ℝ) + Λ * Kg + Ka * Mg := by positivity
  have hH : ∀ p ∈ B, ∀ q ∈ B, dist (H p) (H q) ≤
      ((KG : ℝ) + Λ * Kg + Ka * Mg) * dist p q ^ (α : ℝ) :=
    fun p hp q hq ↦ dist_reducedField_le hell ha hG hKg hMg hp hq
  refine ⟨fun y ↦ H y - H p₀, hC, ?_, ?_, ?_⟩
  · exact (hw.sub hν hr hx hg (ha.continuousOn hα) (hG.continuousOn hα)).sub_const hν (H p₀)
  · refine holderOnWith_of_dist_le hC fun p hp q hq ↦ ?_
    rw [dist_sub_right]; exact hH p hp q hq
  · intro y hy
    rw [← dist_eq_norm]
    refine (hH y hy p₀ hp₀).trans (mul_le_mul_of_nonneg_left ?_ hC)
    refine Real.rpow_le_rpow dist_nonneg ?_ α.2
    linarith [dist_triangle_right y p₀ x, mem_closedBall.1 hy.1, mem_closedBall.1 hp₀.1]

end Div

/-- **Dirichlet flat-boundary `C^{1,α}` regularity** (`Div.C1HolderHalfBallDirichletStatement`). -/
theorem Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution :
    Div.C1HolderHalfBallDirichletStatement E := by
  intro α hα hα1 ν x r lam Λ Ka KG Mf a G f g w hν hr hx hlam hell ha hG hfm hfb hg hw
  set B := halfBall ν x r with hB
  set S := halfBall ν x (r / 2) with hS
  have hSB : S ⊆ B := halfBall_mono ν x (by linarith)
  have huB := uniqueDiffOn_halfBall hν hr hx
  have hg1 : ContDiffOn ℝ 1 g B := by exact_mod_cast hg.1
  obtain ⟨Kg, hKg'⟩ := hg.2
  have hKg : HolderOnWith Kg α (fderivWithin ℝ g B) B :=
    holderOnWith_iff_dist_le.2 fun p hp q hq ↦ by
      rw [← dist_iteratedFDerivWithin_one g g (huB p hp) (huB q hq)]; exact hKg'.dist_le hp hq
  obtain ⟨Mg, hMg⟩ := (isCompact_halfBall ν x r).exists_bound_of_continuousOn
    (hg1.continuousOn_fderivWithin huB le_rfl)
  obtain ⟨G', -, hw', hG', -⟩ :=
    Div.exists_reduced_dirichletClass hα hν hr hx hell ha hG hg1 hKg hMg hw
  obtain ⟨CF, hCF, hflat⟩ := Div.exists_flatDecay_dirichletClass (E := E) hα hα1 (Λ := Λ) hlam
  have h := Div.contDiffHolderOn_one_halfBall_of _ hα hα1 hlam hCF hflat hν hr hx hell ha hG'
    hfm hfb hw'
  rcases le_or_gt ⟪x, ν⟫ (-(r / 2)) with hxs | hxs
  · refine ⟨hw.1.mono hSB, 0, holderOnWith_iff_dist_le.2 fun p hp q hq ↦ ?_⟩
    rw [Div.halfBall_subsingleton hν (by linarith) hxs hp hq, dist_self]; positivity
  have huS := uniqueDiffOn_halfBall hν (by linarith) hxs
  have := Div.contDiffHolderOn_one_add_restrict hSB huS huB h hg
  convert this using 1
  funext y
  simp

/-- **Scaled Dirichlet flat-boundary `C^{1,α}` estimate**
(`Div.C1HolderHalfBallDirichletEstimateStatement`). -/
theorem Div.c1Holder_halfBall_dirichlet_estimate :
    Div.C1HolderHalfBallDirichletEstimateStatement E := by
  intro α hα hα1 lam Λ K hlam
  obtain ⟨CF, hCF, hflat⟩ := Div.exists_flatDecay_dirichletClass (E := E) hα hα1 (Λ := Λ) hlam
  obtain ⟨A, hA, hest⟩ := Div.c1Holder_halfBall_estimate_of _ hα hα1 (K := K) hlam hCF hflat
  set c : ℝ := 1 + 2 ^ (α : ℝ) with hc
  set L : ℝ := 2 + c * (1 + |Λ| + |K|) with hL
  refine ⟨A * L + 1, ?_⟩
  intro ν x r Ka KG Kg Mg Mf a G f g w hν hr hx hell ha hKa hG hfm hfb hg hKg hMg hw
  set B := halfBall ν x r with hB
  set S := halfBall ν x (r / 2) with hS
  have hSB : S ⊆ B := halfBall_mono ν x (by linarith)
  have huB := uniqueDiffOn_halfBall hν hr hx
  have hp₀ := Div.foot_mem_halfBall hν hr hx
  obtain ⟨G', hC, hw', hG', hG'b⟩ :=
    Div.exists_reduced_dirichletClass hα hν hr hx hell ha hG hg hKg hMg hw
  set Cg : ℝ := (KG : ℝ) + Λ * Kg + Ka * Mg with hCg
  have h := hest ν x r Ka (Real.toNNReal Cg) (Cg * (2 * r) ^ (α : ℝ)) Mf a G' f (w - g) hν hr hx
    hell ha hKa hG' hG'b hfm hfb hw'
  rw [Real.coe_toNNReal _ hC] at h
  have hw1 : ContDiffOn ℝ 1 w B := hw.1
  have hwd := hw1.differentiableOn one_ne_zero
  have hgd := hg.differentiableOn one_ne_zero
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg _ hp₀)
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hell _ hp₀).2
  have hosc := Div.regionOsc_sub_le hν hr hx hw1.continuousOn hgd hMg
  have hgrad := Div.norm_fderivWithin_le_sub (isClosed_halfBall ν x r) huB hwd hgd hMg0 hMg x
  have hsem := Div.holderSeminormOn_fderivWithin_le_sub hSB huB hwd hgd hKg
  -- arithmetic
  set s := r ^ (α : ℝ) with hs
  set t := r ^ (1 + (α : ℝ)) with ht
  have hts : t = r * s := by rw [ht, Real.rpow_add hr, Real.rpow_one]
  have h2r : (2 * r) ^ (α : ℝ) = 2 ^ (α : ℝ) * s := Real.mul_rpow (by norm_num) hr.le
  rw [h2r] at h
  have hs0 : 0 ≤ s := by positivity
  have ht0 : 0 ≤ t := by positivity
  have h2α : 0 ≤ (2 : ℝ) ^ (α : ℝ) := by positivity
  set O := regionOsc w B with hO
  have hO0 : 0 ≤ O := (abs_nonneg _).trans (Div.abs_sub_le_regionOsc_halfBall hw1.continuousOn
    hp₀ hp₀)
  have hMf : 0 ≤ Mf := (abs_nonneg _).trans (hfb _ hp₀)
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ Ka * s).trans hKa
  set D' := holderSeminormOn α (fderivWithin ℝ (w - g) B) S
  set gw := ‖fderivWithin ℝ (w - g) B x‖
  have hD'0 : 0 ≤ D' := holderSeminormOn_nonneg _ _ _
  -- the bracket of the generic estimate
  have hKKa : (Ka * s) * (r * Mg) ≤ K * (r * Mg) :=
    mul_le_mul_of_nonneg_right hKa (by positivity)
  have hΛa : Λ * (t * Kg) ≤ |Λ| * (t * Kg) :=
    mul_le_mul_of_nonneg_right (le_abs_self Λ) (by positivity)
  have hP : t * Cg ≤ t * KG + |Λ| * (t * Kg) + K * (r * Mg) := by
    have e : t * Cg = t * KG + Λ * (t * Kg) + (Ka * s) * (r * Mg) := by rw [hCg, hts]; ring
    linarith
  have hP2 := mul_le_mul_of_nonneg_left hP h2α
  have hc0 : 0 ≤ c := by positivity
  have hLe : L = 2 + c + c * |Λ| + c * |K| := by rw [hL]; ring
  have hcΛ0 : 0 ≤ c * |Λ| := by positivity
  have hcK0 : 0 ≤ c * |K| := by positivity
  have hcKK : c * K ≤ c * |K| := mul_le_mul_of_nonneg_left (le_abs_self K) hc0
  have hc1 : c ≤ L := by linarith
  have hcΛ : c * |Λ| ≤ L := by linarith
  have hcK : 2 + c * K ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have f1 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ t * KG)
  have f2 := mul_le_mul_of_nonneg_right hcΛ (by positivity : (0 : ℝ) ≤ t * Kg)
  have f3 := mul_le_mul_of_nonneg_right hcK (by positivity : (0 : ℝ) ≤ r * Mg)
  have f4 := mul_le_mul_of_nonneg_right hL1 hO0
  have f5 := mul_le_mul_of_nonneg_right hL1 (by positivity : (0 : ℝ) ≤ r ^ 2 * Mf)
  set Z := O + t * KG + t * Kg + r * Mg + r ^ 2 * Mf with hZ
  set P := t * KG + |Λ| * (t * Kg) + K * (r * Mg) with hPdef
  have hcP : c * P = c * (t * KG) + (c * |Λ|) * (t * Kg) + (c * K) * (r * Mg) := by
    rw [hPdef]; ring
  have hcP' : c * P = P + 2 ^ (α : ℝ) * P := by rw [hc]; ring
  have hin : regionOsc (w - g) B + t * Cg + r * (Cg * (2 ^ (α : ℝ) * s)) + r ^ 2 * Mf ≤
      L * Z := by
    have e : r * (Cg * (2 ^ (α : ℝ) * s)) = 2 ^ (α : ℝ) * (t * Cg) := by rw [hts]; ring
    have f3' : (2 + c * K) * (r * Mg) = 2 * r * Mg + (c * K) * (r * Mg) := by ring
    rw [e, hZ]
    linarith
  have hAin := mul_le_mul_of_nonneg_left hin hA
  have g1 := mul_le_mul_of_nonneg_left hgrad hr.le
  have g2 := mul_le_mul_of_nonneg_left hsem ht0
  have hZ0 : 0 ≤ Z := by positivity
  have hfin : (A * L + 1) * Z = A * (L * Z) + Z := by ring
  rw [hfin]
  have hZ' : r * Mg + t * Kg ≤ Z := by
    rw [hZ]; have : 0 ≤ r ^ 2 * Mf := by positivity
    have : 0 ≤ t * KG := by positivity
    linarith
  linarith

end BasicElliptic
