/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import BasicElliptic.Defs.Div
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Graph domains

Domains above the graph of a function over a hyperplane, written coordinate-free with a unit
vector `e` (the "vertical" direction):

* `BasicElliptic.Graph.proj e x = x - ⟪x, e⟫ e`, the projection onto `e^⊥`, and `projL e`, the
  same map as a continuous linear map;
* `BasicElliptic.Graph.height e f x = ⟪x, e⟫ - f (proj e x)`, the vertical height above the graph;
* `BasicElliptic.Graph.supergraph e f = {height > 0}` and
  `BasicElliptic.Graph.graph e f = {height = 0}`;
* `BasicElliptic.Graph.foot e f x = x - height e f x • e`, the vertical foot point on the graph;
* `BasicElliptic.Div.IsGraphDirichletSolOn e γ a G f g x r w`: the divergence-form Dirichlet weak
  solution on `closure (supergraph e γ) ∩ ball x r` with `w = g` on the graph (tests vanish on the
  graph).

Only `f ∘ proj e` matters; nothing is assumed of `f` along `e`.
-/

@[expose] public noncomputable section

open Metric RealInnerProductSpace

namespace BasicElliptic

namespace Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal projection `x ↦ x - ⟪x, e⟫ e` onto `e^⊥` (for a unit vector `e`). -/
def proj (e x : E) : E := x - ⟪x, e⟫ • e

/-- `proj e` as a continuous linear map. -/
def projL (e : E) : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e

/-- The signed vertical height of `x` above the graph `{⟪x, e⟫ = f (proj e x)}`. -/
def height (e : E) (f : E → ℝ) (x : E) : ℝ := ⟪x, e⟫ - f (proj e x)

/-- The open region above the graph. -/
def supergraph (e : E) (f : E → ℝ) : Set E := {x | 0 < height e f x}

/-- The graph `{⟪x, e⟫ = f (proj e x)}`. -/
def graph (e : E) (f : E → ℝ) : Set E := {x | height e f x = 0}

/-- The vertical foot point of `x` on the graph. -/
def foot (e : E) (f : E → ℝ) (x : E) : E := x - height e f x • e

end Graph

namespace Div

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Dirichlet weak solution on the region `closure (supergraph e γ) ∩ ball x r` above a graph:
`w` is `C¹` on the region, `w = g` on the graph portion, and the weak identity holds over the region
for every `φ ∈ C¹_c(ball x r)` vanishing on the graph. -/
def IsGraphDirichletSolOn (e : E) (γ : E → ℝ) (a : E → E →L[ℝ] E) (G : E → E) (f g : E → ℝ)
    (x : E) (r : ℝ) (w : E → ℝ) : Prop :=
  IsDirichletSolWithin a G f g (closure (Graph.supergraph e γ) ∩ ball x r) (Graph.graph e γ)
    (ball x r) w

end Div

end BasicElliptic
