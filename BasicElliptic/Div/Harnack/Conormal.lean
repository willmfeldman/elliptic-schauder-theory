/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Statements.Harnack
import BasicElliptic.Div.Harnack.Main
import BasicElliptic.Div.Harnack.ConormalReduce

/-!
# Harnack's inequality for the conormal problem on a half ball

`BasicElliptic.Div.conormal_harnack_halfBall` proves `Div.ConormalHarnackStatement E`: even
reflection (`Div.IsConormalSolOn.evenReflect`) and `Div.HarnackStatement` at radius `2R`
(`Div.conormalHarnackStatement_of_harnack`, `Div/Harnack/ConormalReduce.lean`), applied to
`Div.harnack_ball`.
-/

public section

namespace BasicElliptic.Div

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Harnack's inequality for the conormal problem on a half ball.** -/
theorem conormal_harnack_halfBall : ConormalHarnackStatement E :=
  conormalHarnackStatement_of_harnack E (harnack_ball E)

end BasicElliptic.Div
