/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Statements.Harnack
import BasicElliptic.Div.Harnack.Assemble
import BasicElliptic.Div.Harnack.Iteration
import BasicElliptic.Div.Harnack.Sobolev

/-!
# Moser's Harnack inequality

`BasicElliptic.Div.harnack_ball` proves `Div.HarnackStatement E`.

## Proof

* The Sobolev inequality (`hasSobolevIneq`) holds with exponent `χ = d / (d − 1) ∈ (1, 2]`,
  `d = finrank ℝ E ≥ 2`.
* Moser's iteration (`Div.moser_neg`, `Div.moser_pos`) bounds `ū^{−p}` (`0 < p ≤ 1`) and `ū^p`
  (`0 < p ≤ 1/2`), `ū = w + k`, pointwise by their averages, uniformly in `p`.
* The logarithmic estimate and the Bombieri–Giusti lemma turn these into
  `sup_{B_1} ū ≤ C inf_{B_1} ū`; letting `k ↓ 0` and rescaling gives the statement
  (`Div.harnackStatement_of_moser`).
-/

public section

namespace BasicElliptic.Div

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem one_lt_chi {d : ℝ} (hd : 2 ≤ d) : 1 < d / (d - 1) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

private theorem chi_le_two {d : ℝ} (hd : 2 ≤ d) : d / (d - 1) ≤ 2 := by
  rw [div_le_iff₀ (by linarith)]; linarith

/-- **Moser's Harnack inequality.** -/
theorem harnack_ball : HarnackStatement E :=
  harnackStatement_of_moser
    (fun hd _ _ _ hlam _ hν ↦ by
      obtain ⟨CS, hCS, hSob⟩ := hasSobolevIneq E hd
      have hdR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
      exact moser_neg hlam hν (one_lt_chi hdR) hCS.le hSob)
    (fun hd _ _ _ hlam _ hν ↦ by
      obtain ⟨CS, hCS, hSob⟩ := hasSobolevIneq E hd
      have hdR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
      exact moser_pos hlam hν (one_lt_chi hdR) (chi_le_two hdR) hCS.le hSob)

end BasicElliptic.Div
