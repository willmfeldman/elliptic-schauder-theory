/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Statements.DivGraph
public import BasicElliptic.Div.Graph.Transport
import BasicElliptic.Div.Dirichlet.Main
import BasicElliptic.Holder.Algebra

/-!
# Dirichlet `C^{1,α}` regularity up to a `C^{1,α}` graph portion, divergence form

`Div.c1Holder_graph_dirichlet` proves `Div.C1HolderGraphDirichletStatement`: on
`T = closure (supergraph e γ) ∩ ball x r` above the graph of a `C^{1,α}` function `γ` with slope
`≤ L` and `[∇γ]_α r^α ≤ Kγ`, a Dirichlet weak solution `w ∈ C¹(T)` of `-div (a ∇w - G) = f` with
`w = g` on the graph has `∇w` (within `T`) `α`-Hölder on
`S = closure (supergraph e γ) ∩ closedBall x (r / 2)`, and
`r |∇w| ≤ C Z` on `S`, `r^{1+α} [∇w]_{α,S} ≤ C Z`, where
`Z = osc_T w + r^{1+α} ([G]_α + [∇g]_α) + r (‖G‖_∞ + ‖∇g‖_∞) + r² ‖f‖_∞` and
`C = C(E, α, lam, Λ, K, L, Kγ)`.

The statement assumes `T` nonempty: if the ball lies below the graph then `T = S = ∅`, every
hypothesis holds vacuously (`MG`, `Mf` arbitrary), and the right side `C Z` can be negative.

## Proof

Write `Φ = unflatten e γ`, `Ψ = flatten e γ`, `ℓ = 1 + L` and `s = r / (4 ℓ)`. For `p ∈ S` put
`y = Ψ p` (so `⟪y, e⟫ ≥ 0`); then `Φ (closedBall y s) ⊆ closedBall p (r / 4) ⊆ ball x r`, and
`v = w ∘ Φ` is a Dirichlet solution on `halfBall e y s` with the transported data
(`Div.IsGraphDirichletSolOn.comp_unflatten`). The flat estimate
`Div.c1Holder_halfBall_dirichlet_estimate` with `lam / ℓ²`, `Λ ℓ²` and
`K' = ℓ² ℓ^α K + 2 ℓ Λ Kγ` bounds `s |∇v(y)|` and `s^{1+α} [∇v]_{α, halfBall e y (s/2)}` by
`C₁ (osc_T w + …)`; the transported constants contribute `ℓ² r^{1+α} [G]_α + Kγ r ‖G‖_∞` (and
likewise for `g`), since `Mγ s^α ≤ Kγ`. The qualitative theorem
`Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution` makes that seminorm finite.

Back-transport (`Div.fderivWithin_eq_comp_flatten`): `∇w(p) = ∇v(y) ∘ DΨ(p)`, so
`r |∇w(p)| ≤ 4 ℓ² s |∇v(y)|`. For `p, q ∈ S` with `|p - q| < s / (2 ℓ)` the point `Ψ q` lies in
`halfBall e y (s/2)`, and
`|∇w(p) - ∇w(q)| ≤ [∇v]_α ℓ^{1+α} |p - q|^α + |∇v(Ψ q)| Mγ |p - q|^α` with
`|∇v(Ψ q)| ≤ ℓ |∇w(q)|`. Far pairs use `2 sup |∇w|` and `r ≤ 8 ℓ² |p - q|`.

## References

* [GT] D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001, §6.2, §8.11
  (Cor. 8.36 shape).
-/

open MeasureTheory Metric Set RealInnerProductSpace
open scoped NNReal

@[expose] public section

namespace BasicElliptic

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Div

variable {E}

open Graph

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `p ∈ closedBall x (r / 2)`, `unflatten e γ (closedBall (flatten e γ p) (r / (4 (1 + L))))`
lies in `ball x r`. -/
private theorem image_unflatten_closedBall_subset_ball {e x p : E} {γ : E → ℝ} {L r : ℝ}
    (he : ‖e‖ = 1) (hγ : Differentiable ℝ γ) (hL : ∀ z, ‖fderiv ℝ γ z‖ ≤ L) (hl : 0 < 1 + L)
    (hr : 0 < r) (hp : p ∈ closedBall x (r / 2)) :
    unflatten e γ '' closedBall (flatten e γ p) (r / (4 * (1 + L))) ⊆ ball x r := by
  refine (image_unflatten_closedBall_subset he hγ hL _ _).trans ?_
  rw [unflatten_flatten he]
  have e1 : (1 + L) * (r / (4 * (1 + L))) = r / 4 := by field_simp
  rw [e1]
  intro z hz
  rw [mem_ball]
  rw [mem_closedBall] at hz hp
  linarith [dist_triangle z p x]

/-- `(c s)^{1+α} ≤ c² s^{1+α}` for `c ≥ 1`, `s ≥ 0`, `α ≤ 1`. -/
private theorem rpow_one_add_mul_le {α : ℝ≥0} (hα1 : α < 1) {c s : ℝ} (hc : 1 ≤ c)
    (hs : 0 ≤ s) : (c * s) ^ (1 + (α : ℝ)) ≤ c ^ 2 * s ^ (1 + (α : ℝ)) := by
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  rw [Real.mul_rpow (by linarith) hs]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs _)
  calc c ^ (1 + (α : ℝ)) ≤ c ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc (by linarith)
    _ = c ^ 2 := Real.rpow_two c

/-- The transported Hölder constant `ℓ ℓ^α KG + Mγ MG`, scaled by `s^{1+α}` with `s ≤ r`, is at
most `ℓ² r^{1+α} KG + Kγ r MG` when `Mγ r^α ≤ Kγ`. -/
private theorem rpow_mul_transported_le {α : ℝ≥0} (hα1 : α < 1) {l s r Mγ Kγ KG MG : ℝ}
    (hl : 1 ≤ l) (hs : 0 ≤ s) (hsr : s ≤ r) (hMγ0 : 0 ≤ Mγ) (hMγ : Mγ * r ^ (α : ℝ) ≤ Kγ)
    (hKG : 0 ≤ KG) (hMG : 0 ≤ MG) :
    s ^ (1 + (α : ℝ)) * (l * l ^ (α : ℝ) * KG + Mγ * MG) ≤
      l ^ 2 * (r ^ (1 + (α : ℝ)) * KG) + Kγ * (r * MG) := by
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  have hl0 : 0 ≤ l := by linarith
  have h1 : s ^ (1 + (α : ℝ)) ≤ r ^ (1 + (α : ℝ)) := Real.rpow_le_rpow hs hsr (by positivity)
  have h2 : l ^ (α : ℝ) ≤ l := Real.rpow_le_self_of_one_le hl hα1'
  have h3 : s ^ (1 + (α : ℝ)) = s * s ^ (α : ℝ) := by
    rw [Real.rpow_add' hs (by positivity), Real.rpow_one]
  have h4 : Mγ * s ^ (α : ℝ) ≤ Kγ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs hsr α.2) hMγ0).trans hMγ
  have e : s ^ (1 + (α : ℝ)) * (l * l ^ (α : ℝ) * KG + Mγ * MG) =
      (l * l ^ (α : ℝ)) * (s ^ (1 + (α : ℝ)) * KG) + (Mγ * s ^ (α : ℝ)) * (s * MG) := by
    rw [h3]; ring
  rw [e, sq]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left h2 hl0) (mul_le_mul_of_nonneg_right h1 hKG)
      (mul_nonneg (Real.rpow_nonneg hs _) hKG) (mul_nonneg hl0 hl0))
    (mul_le_mul h4 (mul_le_mul_of_nonneg_right hsr hMG) (mul_nonneg hs hMG)
      ((mul_nonneg hMγ0 (Real.rpow_nonneg hs _)).trans h4))

end Div

open Graph

/-- **Dirichlet `C^{1,α}` regularity and scaled estimate up to a `C^{1,α}` graph portion,
divergence form** (`Div.C1HolderGraphDirichletStatement`; GT Cor. 8.36 shape). -/
theorem Div.c1Holder_graph_dirichlet : Div.C1HolderGraphDirichletStatement E := by
  intro α hα hα1 lam Λ K L Kγ hlam
  rcases lt_or_ge L 0 with hLn | hL0
  · refine ⟨0, fun _ _ _ γ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hL ↦ ?_⟩
    exact absurd ((norm_nonneg _).trans (hL 0)) (not_le.2 hLn)
  lift L to ℝ≥0 using hL0
  have hl1 : (1 : ℝ) ≤ 1 + L := by have : (0 : ℝ) ≤ L := L.2; linarith
  have hl0 : (0 : ℝ) < 1 + L := by positivity
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  obtain ⟨C1, hC1⟩ := Div.c1Holder_halfBall_dirichlet_estimate E α hα hα1 (lam / (1 + L) ^ 2)
    (Λ * (1 + L) ^ 2) ((1 + L) ^ 2 * (1 + L) ^ (α : ℝ) * K + 2 * (1 + L) * Λ * Kγ)
    (div_pos hlam (by positivity))
  obtain ⟨A, hC1A⟩ : ∃ A : ℝ≥0, C1 ≤ A := ⟨C1.toNNReal, Real.le_coe_toNNReal C1⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + L) ^ 2 + |Kγ| + 1 := ⟨_, rfl⟩
  obtain ⟨Cg, hCg⟩ : ∃ Cg : ℝ, Cg = 4 * (1 + L) ^ 2 * (A * c0) := ⟨_, rfl⟩
  obtain ⟨Ch, hCh⟩ : ∃ Ch : ℝ, Ch = 16 * (1 + L) ^ 4 * (A * c0) + (1 + L) * |Kγ| * Cg +
      16 * (1 + L) ^ 2 * Cg := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; positivity
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  have hCh0 : 0 ≤ Ch := by rw [hCh]; positivity
  refine ⟨Cg + Ch, ?_⟩
  intro e x r γ Mγ Ka KG Kg MG Mg Mf a G f g w he hr hγ hH hL hMγ hell ha hKa hG hMG hfm hfb hg
    hKg hMg hwc hw hne
  set T := closure (supergraph e γ) ∩ ball x r with hT
  set S := closure (supergraph e γ) ∩ closedBall x (r / 2) with hS
  obtain ⟨p₀, hp₀⟩ := hne
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hell p₀ hp₀).2
  have hMG0 : 0 ≤ MG := (norm_nonneg _).trans (hMG p₀ hp₀)
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hfb p₀ hp₀)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg p₀ hp₀.2)
  have hKγ0 : 0 ≤ Kγ := (by positivity : (0 : ℝ) ≤ Mγ * r ^ (α : ℝ)).trans hMγ
  have hKγa : |Kγ| = Kγ := abs_of_nonneg hKγ0
  have hγd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hwd : DifferentiableOn ℝ w T := hw.1.differentiableOn one_ne_zero
  have hcpt : IsCompact (closure (supergraph e γ) ∩ closedBall x r) :=
    (isCompact_closedBall x r).inter_left isClosed_closure
  have hTK : T ⊆ closure (supergraph e γ) ∩ closedBall x r :=
    inter_subset_inter_right _ ball_subset_closedBall
  have hba : BddAbove (w '' T) := (hcpt.bddAbove_image hwc).mono (image_mono hTK)
  have hbb : BddBelow (w '' T) := (hcpt.bddBelow_image hwc).mono (image_mono hTK)
  have hO0 : 0 ≤ regionOsc w T := by
    rw [regionOsc_def]
    exact sub_nonneg.2 (csInf_le_csSup (Set.Nonempty.image w ⟨p₀, hp₀⟩) hbb hba)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = regionOsc w T + r ^ (1 + (α : ℝ)) * (KG + Kg) +
      r * (MG + Mg) + r ^ 2 * Mf := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = r / (4 * (1 + L)) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; positivity
  have hrs : r = 4 * (1 + L) * s := by rw [hs_def]; field_simp
  have hsr : s ≤ r := by rw [hrs]; nlinarith
  -- the flat estimate at the flattened image of each point of `S`
  have key : ∀ p ∈ S,
      unflatten e γ '' closedBall (flatten e γ p) s ⊆ ball x r ∧
      s * ‖fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) (halfBall e (flatten e γ p) s)
        (flatten e γ p)‖ ≤ A * c0 * Z ∧
      s ^ (1 + (α : ℝ)) * holderSeminormOn α
        (fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) (halfBall e (flatten e γ p) s))
        (halfBall e (flatten e γ p) (s / 2)) ≤ A * c0 * Z ∧
      eHolderSeminormOn α
        (fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) (halfBall e (flatten e γ p) s))
        (halfBall e (flatten e γ p) (s / 2)) ≠ ⊤ := by
    intro p hp
    set y := flatten e γ p with hy
    set v : E → ℝ := fun z ↦ w (unflatten e γ z) with hv
    set B := halfBall e y s with hB
    have hy0 : 0 ≤ ⟪y, e⟫ := flatten_mem_halfSpace he hγd.continuous hp.1
    have hys : -s < ⟪y, e⟫ := by linarith
    have hsub : unflatten e γ '' closedBall y s ⊆ ball x r := by
      rw [hs_def]; exact Div.image_unflatten_closedBall_subset_ball he hγd hL hl0 hr hp.2
    have hmaps := mapsTo_unflatten_halfBall he hγd.continuous hsub
    have huB : UniqueDiffOn ℝ B := uniqueDiffOn_halfBall he hs hys
    have hyB : y ∈ B := ⟨mem_closedBall_self hs.le, hy0⟩
    have hell' := isUniformlyElliptic_flatCoeff he hL hlam.le hell hmaps
    have ha' := holderOnWith_flatCoeff he hγd hL hH ha (fun q hq ↦ (hell q hq).2) hΛ hmaps
    have h2Λ : 0 ≤ 2 * (1 + (L : ℝ)) * Λ := by positivity
    have hKa' : ((Real.toNNReal ((1 + L) ^ 2 * (1 + L) ^ (α : ℝ) * Ka +
        2 * (1 + L) * Λ * Mγ) : ℝ≥0) : ℝ) * s ^ (α : ℝ) ≤
        (1 + L) ^ 2 * (1 + L) ^ (α : ℝ) * K + 2 * (1 + L) * Λ * Kγ := by
      have hx0 : 0 ≤ (1 + (L : ℝ)) ^ 2 * (1 + L) ^ (α : ℝ) * Ka + 2 * (1 + L) * Λ * Mγ := by
        positivity
      rw [Real.coe_toNNReal _ hx0]
      have hsα : s ^ (α : ℝ) ≤ r ^ (α : ℝ) := Real.rpow_le_rpow hs.le hsr α.2
      calc _ ≤ ((1 + L) ^ 2 * (1 + L) ^ (α : ℝ) * Ka + 2 * (1 + L) * Λ * Mγ) *
            r ^ (α : ℝ) := mul_le_mul_of_nonneg_left hsα hx0
        _ = (1 + L) ^ 2 * (1 + L) ^ (α : ℝ) * (Ka * r ^ (α : ℝ)) +
            2 * (1 + L) * Λ * (Mγ * r ^ (α : ℝ)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hKa (by positivity))
            (mul_le_mul_of_nonneg_left hMγ h2Λ)
    have hG' := holderOnWith_flatField he hγd hL hH hG hMG hMG0 hmaps
    have hfm' := aestronglyMeasurable_comp_unflatten he hγd hfm hmaps
    have hfb' : ∀ z ∈ B, |f (unflatten e γ z)| ≤ Mf := fun z hz ↦ hfb _ (hmaps hz)
    have hg' : ContDiffOn ℝ 1 (fun z ↦ g (unflatten e γ z)) B :=
      (hg.comp (contDiff_unflatten hγ)).contDiffOn
    have hMgT : ∀ q ∈ T, ‖fderiv ℝ g q‖ ≤ Mg := fun q hq ↦ hMg q hq.2
    have hKg' := holderOnWith_fderivWithin_comp_unflatten he hγd hL hH hgd (hKg.holderOnWith T)
      hMgT hMg0 hmaps huB
    have hMg' : ∀ z ∈ B, ‖fderivWithin ℝ (fun z ↦ g (unflatten e γ z)) B z‖ ≤ (1 + L) * Mg :=
      fun z hz ↦ norm_fderivWithin_comp_unflatten_le he hγd hL hgd hMgT hmaps huB hz
    have hw' := hw.comp_unflatten he hγ hs hys hsub
    have hest := hC1 e y s _ _ _ ((1 + L) * Mg) Mf _ _ _ _ _ he hs hys hell' ha' hKa' hG' hfm'
      hfb' hg' hKg' hMg' hw'
    -- finiteness of the seminorm from the qualitative theorem
    have hgCH : ContDiffHolderOn 1 α (fun z ↦ g (unflatten e γ z)) B :=
      ⟨by exact_mod_cast hg', _, holderOnWith_iff_dist_le.2 fun z hz z' hz' ↦ by
        rw [dist_iteratedFDerivWithin_one _ _ (huB z hz) (huB z' hz')]
        exact hKg'.dist_le hz hz'⟩
    have hqual := Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution E α hα hα1 e y s
      (lam / (1 + L) ^ 2) (Λ * (1 + L) ^ 2) _ _ Mf _ _ _ _ _ he hs hys
      (div_pos hlam (by positivity)) hell' ha' hG' hfm' hfb' hgCH hw'
    obtain ⟨Cv, hCv⟩ := hqual.2
    have hvd : DifferentiableOn ℝ v B := hw'.1.differentiableOn one_ne_zero
    have huBh : UniqueDiffOn ℝ (halfBall e y (s / 2)) :=
      uniqueDiffOn_halfBall he (half_pos hs) (by linarith)
    have hBh : halfBall e y (s / 2) ⊆ B := halfBall_mono e y (by linarith)
    have hfin : eHolderSeminormOn α (fderivWithin ℝ v B) (halfBall e y (s / 2)) ≠ ⊤ := by
      refine (eHolderSeminormOn_lt_top_of_holderOnWith (C := Cv)
        (holderOnWith_iff_dist_le.2 fun z hz z' hz' ↦ ?_)).ne
      rw [← fderivWithin_subset hBh (huBh z hz) (hvd z (hBh hz)),
        ← fderivWithin_subset hBh (huBh z' hz') (hvd z' (hBh hz')),
        ← dist_iteratedFDerivWithin_one v v (huBh z hz) (huBh z' hz')]
      exact hCv.dist_le hz hz'
    -- the bracket of the flat estimate
    have hvsub : v '' B ⊆ w '' T := by
      rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem w (hmaps hz)
    have hoscv0 : 0 ≤ regionOsc v B := by
      rw [regionOsc_def]
      exact sub_nonneg.2 (csInf_le_csSup (Set.Nonempty.image v ⟨y, hyB⟩) (hbb.mono hvsub)
        (hba.mono hvsub))
    have hosc := regionOsc_comp_unflatten_le he hγd.continuous hsub ⟨y, hyB⟩ hba hbb
    have hKGb := Div.rpow_mul_transported_le hα1 hl1 hs.le hsr Mγ.coe_nonneg hMγ KG.coe_nonneg hMG0
    have hKgb := Div.rpow_mul_transported_le hα1 hl1 hs.le hsr Mγ.coe_nonneg hMγ Kg.coe_nonneg hMg0
    rw [Real.coe_toNNReal ((1 + L) * (1 + L) ^ (α : ℝ) * KG + Mγ * MG) (by positivity),
      Real.coe_toNNReal ((1 + L) * (1 + L) ^ (α : ℝ) * Kg + Mg * Mγ) (by positivity),
      mul_comm Mg (Mγ : ℝ)] at hest
    have hc1 : 1 ≤ c0 := by
      rw [hc0]; linarith only [abs_nonneg Kγ, sq_nonneg (1 + (L : ℝ))]
    have hcA : (1 + (L : ℝ)) ^ 2 ≤ c0 := by rw [hc0]; linarith only [abs_nonneg Kγ]
    have hcB : Kγ + (1 + (L : ℝ)) ^ 2 ≤ c0 := by rw [hc0, hKγa]; linarith only []
    have hL2 : 1 + (L : ℝ) ≤ (1 + L) ^ 2 := by nlinarith only [hl1]
    have sMg : s * ((1 + L) * Mg) ≤ (1 + L) ^ 2 * (r * Mg) := by
      rw [show s * ((1 + L) * Mg) = (1 + L) * (s * Mg) by ring]
      exact mul_le_mul hL2 (mul_le_mul_of_nonneg_right hsr hMg0) (by positivity)
        (by positivity)
    have s2 : s ^ 2 * Mf ≤ r ^ 2 * Mf :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsr 2) hMf0
    have p1 : regionOsc w T ≤ c0 * regionOsc w T := le_mul_of_one_le_left hO0 hc1
    have p2 : (1 + (L : ℝ)) ^ 2 * (r ^ (1 + (α : ℝ)) * (KG + Kg)) ≤
        c0 * (r ^ (1 + (α : ℝ)) * (KG + Kg)) := mul_le_mul_of_nonneg_right hcA (by positivity)
    have p3 : (Kγ + (1 + (L : ℝ)) ^ 2) * (r * (MG + Mg)) ≤ c0 * (r * (MG + Mg)) :=
      mul_le_mul_of_nonneg_right hcB (by positivity)
    have p4 : r ^ 2 * Mf ≤ c0 * (r ^ 2 * Mf) := le_mul_of_one_le_left (by positivity) hc1
    have p5 : 0 ≤ (1 + (L : ℝ)) ^ 2 * (r * MG) := by positivity
    have hbr : regionOsc v B +
        s ^ (1 + (α : ℝ)) * ((1 + L) * (1 + L) ^ (α : ℝ) * KG + Mγ * MG) +
        s ^ (1 + (α : ℝ)) * ((1 + L) * (1 + L) ^ (α : ℝ) * Kg + Mγ * Mg) +
        s * ((1 + L) * Mg) + s ^ 2 * Mf ≤ c0 * Z := by
      rw [hZ]
      linear_combination hosc + hKGb + hKgb + sMg + s2 + p1 + p2 + p3 + p4 + p5
    have hbr0 : 0 ≤ regionOsc v B +
        s ^ (1 + (α : ℝ)) * ((1 + L) * (1 + L) ^ (α : ℝ) * KG + Mγ * MG) +
        s ^ (1 + (α : ℝ)) * ((1 + L) * (1 + L) ^ (α : ℝ) * Kg + Mγ * Mg) +
        s * ((1 + L) * Mg) + s ^ 2 * Mf := by positivity
    have hfinal := hest.trans ((mul_le_mul_of_nonneg_right hC1A hbr0).trans
      (mul_le_mul_of_nonneg_left hbr A.2))
    have hg0 : 0 ≤ s * ‖fderivWithin ℝ v B y‖ := by positivity
    have hh0 : 0 ≤ s ^ (1 + (α : ℝ)) *
        holderSeminormOn α (fderivWithin ℝ v B) (halfBall e y (s / 2)) := by
      have := holderSeminormOn_nonneg α (fderivWithin ℝ v B) (halfBall e y (s / 2))
      positivity
    refine ⟨hsub, ?_, ?_, hfin⟩
    · linarith
    · linarith
  -- gradient bound
  have hpT : ∀ p ∈ S, p ∈ T := fun p hp ↦ ⟨hp.1, closedBall_subset_ball (by linarith) hp.2⟩
  have hgrad : ∀ p ∈ S, r * ‖fderivWithin ℝ w T p‖ ≤ Cg * Z := by
    intro p hp
    obtain ⟨hsub, h1, -, -⟩ := key p hp
    rw [fderivWithin_eq_comp_flatten he hγd hL hwd hsub (hpT p hp) (mem_ball_self hs)]
    set V := fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) (halfBall e (flatten e γ p) s)
      (flatten e γ p)
    have hn := ContinuousLinearMap.opNorm_comp_le V (flattenDeriv e γ p)
    have hJ := norm_flattenDeriv_le he hL p
    calc r * ‖V.comp (flattenDeriv e γ p)‖ ≤ r * (‖V‖ * (1 + L)) :=
          mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _)))
            hr.le
      _ = 4 * (1 + L) ^ 2 * (s * ‖V‖) := by rw [hrs]; ring
      _ ≤ 4 * (1 + L) ^ 2 * (A * c0 * Z) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Cg * Z := by rw [hCg]; ring
  -- scaled Hölder bound
  have hhol : ∀ p ∈ S, ∀ q ∈ S, r ^ (1 + (α : ℝ)) *
      dist (fderivWithin ℝ w T p) (fderivWithin ℝ w T q) ≤ Ch * Z * dist p q ^ (α : ℝ) := by
    intro p hp q hq
    have hd0 : 0 ≤ dist p q ^ (α : ℝ) := by positivity
    have hr1 : r ^ (1 + (α : ℝ)) = r ^ (α : ℝ) * r := by
      rw [Real.rpow_add hr, Real.rpow_one, mul_comm]
    have hη : 0 < s / (2 * (1 + L)) := by positivity
    rcases lt_or_ge (dist p q) (s / (2 * (1 + L))) with hnear | hfar
    · obtain ⟨hsub, -, h2, hfin⟩ := key p hp
      set y := flatten e γ p with hy
      set y' := flatten e γ q with hy'
      set B := halfBall e y s with hB
      set V := fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) B y with hV
      set V' := fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) B y' with hV'
      set D := holderSeminormOn α (fderivWithin ℝ (fun z ↦ w (unflatten e γ z)) B)
        (halfBall e y (s / 2)) with hD
      have hyy' : dist y y' ≤ (1 + L) * dist p q := by
        rw [dist_eq_norm, dist_eq_norm]; exact norm_flatten_sub_le he hγd hL p q
      have hyy's : dist y' y < s / 2 := by
        rw [dist_comm]
        calc dist y y' ≤ (1 + L) * dist p q := hyy'
          _ < (1 + L) * (s / (2 * (1 + L))) := mul_lt_mul_of_pos_left hnear hl0
          _ = s / 2 := by field_simp
      have hy'h : y' ∈ halfBall e y (s / 2) :=
        ⟨mem_closedBall.2 hyy's.le, flatten_mem_halfSpace he hγd.continuous hq.1⟩
      have hyh : y ∈ halfBall e y (s / 2) :=
        ⟨mem_closedBall_self (by positivity), flatten_mem_halfSpace he hγd.continuous hp.1⟩
      have hy'b : y' ∈ ball y s := mem_ball.2 (by linarith)
      have hpe : fderivWithin ℝ w T p = V.comp (flattenDeriv e γ p) :=
        fderivWithin_eq_comp_flatten he hγd hL hwd hsub (hpT p hp) (mem_ball_self hs)
      have hqe : fderivWithin ℝ w T q = V'.comp (flattenDeriv e γ q) :=
        fderivWithin_eq_comp_flatten he hγd hL hwd hsub (hpT q hq) hy'b
      have hV'e : V' = (fderivWithin ℝ w T q).comp (unflattenDeriv e γ y') := by
        rw [hqe, ContinuousLinearMap.comp_assoc,
          flattenDeriv_comp_unflattenDeriv he (proj_flatten he q).symm,
          ContinuousLinearMap.comp_id]
      have hV'n : ‖V'‖ ≤ ‖fderivWithin ℝ w T q‖ * (1 + L) := by
        rw [hV'e]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_unflattenDeriv_le he hL _) (norm_nonneg _))
      have hsplit : V.comp (flattenDeriv e γ p) - V'.comp (flattenDeriv e γ q) =
          (V - V').comp (flattenDeriv e γ p) +
            V'.comp (flattenDeriv e γ p - flattenDeriv e γ q) := by
        simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; abel
      have hDv : ‖V - V'‖ ≤ D * dist y y' ^ (α : ℝ) := by
        rw [← dist_eq_norm]; exact dist_le_holderSeminormOn_mul hfin hyh hy'h
      have hyα : dist y y' ^ (α : ℝ) ≤ (1 + L) * dist p q ^ (α : ℝ) := by
        calc dist y y' ^ (α : ℝ) ≤ ((1 + L) * dist p q) ^ (α : ℝ) :=
              Real.rpow_le_rpow dist_nonneg hyy' α.2
          _ = (1 + L) ^ (α : ℝ) * dist p q ^ (α : ℝ) := Real.mul_rpow hl0.le dist_nonneg
          _ ≤ (1 + L) * dist p q ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hl1 hα1') hd0
      have hJ := norm_flattenDeriv_le he hL p
      have hJJ : ‖flattenDeriv e γ p - flattenDeriv e γ q‖ ≤ Mγ * dist p q ^ (α : ℝ) := by
        rw [dist_eq_norm]; exact norm_flattenDeriv_sub_le he hH p q
      have hD0 : 0 ≤ D := holderSeminormOn_nonneg _ _ _
      have hdist : dist (fderivWithin ℝ w T p) (fderivWithin ℝ w T q) ≤
          (D * ((1 + L) * dist p q ^ (α : ℝ))) * (1 + L) +
            (‖fderivWithin ℝ w T q‖ * (1 + L)) * (Mγ * dist p q ^ (α : ℝ)) := by
        have hdn : dist (fderivWithin ℝ w T p) (fderivWithin ℝ w T q) =
            ‖V.comp (flattenDeriv e γ p) - V'.comp (flattenDeriv e γ q)‖ := by
          rw [dist_eq_norm, hpe, hqe]
        rw [hdn, hsplit]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (hDv.trans (mul_le_mul_of_nonneg_left hyα hD0)) hJ (norm_nonneg _) (by positivity))
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul hV'n hJJ (norm_nonneg _) (by positivity))
      have hR : r ^ (1 + (α : ℝ)) * D ≤ 16 * (1 + L) ^ 2 * (A * c0 * Z) := by
        have h4 : (4 * (1 + (L : ℝ))) ^ 2 = 16 * (1 + L) ^ 2 := by ring
        calc r ^ (1 + (α : ℝ)) * D ≤ (4 * (1 + L)) ^ 2 * s ^ (1 + (α : ℝ)) * D := by
              rw [hrs]
              exact mul_le_mul_of_nonneg_right
                (Div.rpow_one_add_mul_le hα1 (by linarith) hs.le) hD0
          _ = 16 * (1 + L) ^ 2 * (s ^ (1 + (α : ℝ)) * D) := by rw [h4]; ring
          _ ≤ 16 * (1 + L) ^ 2 * (A * c0 * Z) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
      have hQ : r ^ (1 + (α : ℝ)) * (‖fderivWithin ℝ w T q‖ * Mγ) ≤ Kγ * (Cg * Z) := by
        rw [show r ^ (1 + (α : ℝ)) * (‖fderivWithin ℝ w T q‖ * Mγ) =
          (Mγ * r ^ (α : ℝ)) * (r * ‖fderivWithin ℝ w T q‖) by rw [hr1]; ring]
        exact mul_le_mul hMγ (hgrad q hq) (by positivity) hKγ0
      have ha' := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ r ^ (1 + (α : ℝ)))
      have hb' := mul_le_mul_of_nonneg_left hR
        (by positivity : 0 ≤ (1 + (L : ℝ)) ^ 2 * dist p q ^ (α : ℝ))
      have hc' := mul_le_mul_of_nonneg_left hQ
        (by positivity : 0 ≤ (1 + (L : ℝ)) * dist p q ^ (α : ℝ))
      have hd' : 0 ≤ 16 * (1 + (L : ℝ)) ^ 2 * Cg * Z * dist p q ^ (α : ℝ) := by positivity
      rw [hCh, hKγa]
      linear_combination ha' + hb' + hc' + hd'
    · have h1 := hgrad p hp
      have h2 := hgrad q hq
      have hdist := dist_le_norm_add_norm (fderivWithin ℝ w T p) (fderivWithin ℝ w T q)
      have hrη : r = 8 * (1 + L) ^ 2 * (s / (2 * (1 + L))) := by rw [hrs]; field_simp; ring
      have hrα : r ^ (α : ℝ) ≤ 8 * (1 + L) ^ 2 * dist p q ^ (α : ℝ) := by
        rw [hrη, Real.mul_rpow (by positivity) hη.le]
        exact mul_le_mul (Real.rpow_le_self_of_one_le (by nlinarith only [hl1]) hα1')
          (Real.rpow_le_rpow hη.le hfar α.2) (by positivity) (by positivity)
      have ha' : r ^ (1 + (α : ℝ)) * dist (fderivWithin ℝ w T p) (fderivWithin ℝ w T q) ≤
          r ^ (α : ℝ) * (2 * (Cg * Z)) := by
        rw [hr1, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith only [mul_le_mul_of_nonneg_left hdist hr.le, h1, h2]
      have hb' := mul_le_mul_of_nonneg_right hrα (by positivity : 0 ≤ 2 * (Cg * Z))
      have hc' : 0 ≤ (16 * (1 + L) ^ 4 * (A * c0) + (1 + L) * |Kγ| * Cg) * Z *
          dist p q ^ (α : ℝ) := by positivity
      rw [hCh]
      linear_combination ha' + hb' + hc'
  -- assembly
  have hrα0 : 0 < r ^ (1 + (α : ℝ)) := by positivity
  have hdiv : ∀ p ∈ S, ∀ q ∈ S, dist (fderivWithin ℝ w T p) (fderivWithin ℝ w T q) ≤
      Ch * Z / r ^ (1 + (α : ℝ)) * dist p q ^ (α : ℝ) := fun p hp q hq ↦ by
    rw [div_mul_eq_mul_div, le_div_iff₀ hrα0, mul_comm]; exact hhol p hp q hq
  have hC0 : 0 ≤ Ch * Z / r ^ (1 + (α : ℝ)) := by positivity
  rw [← hZ]
  refine ⟨⟨_, holderOnWith_of_dist_le hC0 hdiv⟩, fun p hp ↦ ?_, ?_⟩
  · rw [add_mul]; linarith [hgrad p hp, mul_nonneg hCh0 hZ0]
  · have h := holderSeminormOn_le_of_dist_le hC0 hdiv
    calc r ^ (1 + (α : ℝ)) * holderSeminormOn α (fderivWithin ℝ w T) S ≤
          r ^ (1 + (α : ℝ)) * (Ch * Z / r ^ (1 + (α : ℝ))) :=
          mul_le_mul_of_nonneg_left h hrα0.le
      _ = Ch * Z := by field_simp
      _ ≤ (Cg + Ch) * Z := by rw [add_mul]; linarith [mul_nonneg hCg0 hZ0]

end BasicElliptic
