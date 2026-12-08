/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Vocabulary: `BasicElliptic/Harmonic/DirichletExterior.lean`

Part of the challenge vocabulary, split along the library's module boundaries (see
`../Vocabulary.lean`). Only the uniform exterior sphere condition is restated; harmonicity is
Mathlib's `InnerProductSpace.HarmonicOnNhd`, imported here so the challenge statements can use it.
-/

@[expose] public section

/-!
## `BasicElliptic/Harmonic/DirichletExterior.lean`

The uniform exterior sphere condition.
-/

open InnerProductSpace Metric Module Set Filter Topology
open scoped NNReal

namespace BasicElliptic

section Metric

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- **Uniform exterior sphere condition.** There is a radius `R > 0` such that every point `x₀`
of `frontier U` lies on a sphere of radius `R` about some `y` whose open ball misses
`closure U`. Same shape as `ViscositySolns.UniformExteriorSphere`. -/
def UniformExteriorSphereOn (U : Set E) : Prop :=
  ∃ R > 0, ∀ x₀ ∈ frontier U, ∃ y, dist x₀ y = R ∧ ∀ x ∈ closure U, R ≤ dist x y

end Metric

end BasicElliptic
