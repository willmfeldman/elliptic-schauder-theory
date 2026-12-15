/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

import BasicElliptic

/-!
# Axiom check for the headline theorems and the third-order estimate (release gate)

Checked with `lake env lean scripts/check_axioms.lean` (CI). Each `#guard_msgs` fails the
elaboration unless `#print axioms` reports exactly `propext`, `Classical.choice` and
`Quot.sound` (in particular no `sorryAx` and no extra axiom); whitespace is compared laxly
because the message is line-wrapped by the pretty printer. The list is the README headline
table, followed by the uniform third-order estimate (README, "Further result") and the Dirichlet
and graph-boundary results (README, "Dirichlet problems and `C^{1,α}` graph boundaries"), then the
two Harnack inequalities;
`formalization.yaml` lists the same names and `scripts/check-formalization-manifest.rb` checks
them independently.
-/

/--
info: 'BasicElliptic.Div.contDiffHolderOn_one_of_isWeakSolution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.contDiffHolderOn_one_of_isWeakSolution

/--
info: 'BasicElliptic.Div.c1Holder_ball_estimate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.c1Holder_ball_estimate

/--
info: 'BasicElliptic.Div.contDiffHolderOn_one_halfBall_of_isConormalSolution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.contDiffHolderOn_one_halfBall_of_isConormalSolution

/--
info: 'BasicElliptic.Div.c1Holder_halfBall_estimate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.c1Holder_halfBall_estimate

/--
info: 'BasicElliptic.Div.isConormalSolOn_of_strong'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.isConormalSolOn_of_strong

/--
info: 'BasicElliptic.Div.isQuasilinearConormalSolOn_of_strong'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.isQuasilinearConormalSolOn_of_strong

/--
info: 'BasicElliptic.Div.IsConormalSolOn.evenReflect'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.IsConormalSolOn.evenReflect

/--
info: 'BasicElliptic.Div.contDiffHolderOn_two_halfBall_of_c1Holder_coeff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.contDiffHolderOn_two_halfBall_of_c1Holder_coeff

/--
info: 'BasicElliptic.Div.contDiffOn_halfBall_of_quasilinear_conormal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.contDiffOn_halfBall_of_quasilinear_conormal

/--
info: 'BasicElliptic.Div.quasilinear_conormal_estimate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.quasilinear_conormal_estimate

/--
info: 'BasicElliptic.Div.quasilinear_conormal_estimate_three'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.quasilinear_conormal_estimate_three

/--
info: 'BasicElliptic.Nondiv.contDiffHolderOn_two_of_isSolution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Nondiv.contDiffHolderOn_two_of_isSolution

/--
info: 'BasicElliptic.Nondiv.schauder_ball_estimate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Nondiv.schauder_ball_estimate

/--
info: 'BasicElliptic.Nondiv.schauder_halfBall_conormal'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Nondiv.schauder_halfBall_conormal

/--
info: 'BasicElliptic.Nondiv.schauder_halfBall_dirichlet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Nondiv.schauder_halfBall_dirichlet

/--
info: 'BasicElliptic.holderOnWith_of_campanato'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.holderOnWith_of_campanato

/--
info: 'BasicElliptic.contDiffHolderOn_two_of_polyApprox'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.contDiffHolderOn_two_of_polyApprox

/--
info: 'BasicElliptic.Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.contDiffHolderOn_one_halfBall_of_isDirichletSolution

/--
info: 'BasicElliptic.Div.c1Holder_halfBall_dirichlet_estimate'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.c1Holder_halfBall_dirichlet_estimate

/--
info: 'BasicElliptic.Div.isDirichletSolOn_of_strong'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.isDirichletSolOn_of_strong

/--
info: 'BasicElliptic.Div.isGraphDirichletSolOn_of_strong'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.isGraphDirichletSolOn_of_strong

/--
info: 'BasicElliptic.Div.isGraphDirichletSolOn_one_of_harmonic'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.isGraphDirichletSolOn_one_of_harmonic

/--
info: 'BasicElliptic.Graph.harmonic_c1Holder_graph'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Graph.harmonic_c1Holder_graph

/--
info: 'BasicElliptic.Graph.harmonic_dirichlet_graph'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Graph.harmonic_dirichlet_graph

/--
info: 'BasicElliptic.Div.c1Holder_graph_dirichlet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.c1Holder_graph_dirichlet

/--
info: 'BasicElliptic.exists_harmonic_of_uniformExteriorSphere'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.exists_harmonic_of_uniformExteriorSphere

/--
info: 'BasicElliptic.Div.harnack_ball'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.harnack_ball

/--
info: 'BasicElliptic.Div.conormal_harnack_halfBall'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BasicElliptic.Div.conormal_harnack_halfBall
