/-
Comparison of auxiliary fiber norms adapted from
AtiyahSinger/Topology/ComplexLineThomDefect.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import ComplexGeometryHRR.CocycleChern
public import AtiyahSinger.Topology.LineCharacteristicClasses
public import AtiyahSinger.Topology.LineFirstChernComparison
public import AtiyahSinger.Topology.EvenCohomologyPolynomialEvaluation

@[expose] public section

/-! The first positive component of the Chern character of a line cocycle. -/

noncomputable section
open Bundle CategoryTheory AtiyahSinger AtiyahSinger.ComplexBundle ComplexGeometry
namespace IndexInterop

variable {X : Type} [TopologicalSpace X]
  (L : X → Type) [∀ x, NormedAddCommGroup (L x)] [∀ x, NormedSpace ℂ (L x)]
  [TopologicalSpace (TotalSpace Unit L)] [IsFiniteRank L]
  (h : ContinuousHermitianMetric L) (r : ∀ x, Module.finrank ℂ (L x) = 1)

theorem line_character_first :
    globalChernCharacterComponent L h 1 =
      singularCohomologyRationalization X 2 (firstChernClass L r) := by
  have hnorm := @firstChernClass_eq_of_iso X _ L h.fiberNormedAddCommGroup
    (fun x ↦ (h.fiberInnerProductSpace x).toNormedSpace) _ _ r L
    (inferInstance : ∀ x, NormedAddCommGroup (L x))
    (inferInstance : ∀ x, NormedSpace ℂ (L x)) _ _ r (Iso.refl L)
  have hc := (globalChernClass_one_eq_firstChernClass_of_finrank_eq_one L h r).trans hnorm
  rw [globalChernCharacterComponent_eq_pow_of_finrank_eq_one L h r 1, hc, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul]
  apply singularEvenCohomologyOf_injective ℚ X 1
  exact (singularEvenCohomologyOf_degreeTwoPow ℚ X
    (singularCohomologyRationalization X 2 (firstChernClass L r)) 1).trans (pow_one _)

section Cocycle
attribute [local instance] normOnFiber scalarsOnFiber
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] (K : LineCocycle E X ι)
local instance : TopologicalSpace (TotalSpace Unit K.bundleCore.Fiber) :=
  unitTopology K.bundleCore.Fiber
local instance : IsFiniteRank K.bundleCore.Fiber := line_finite K.bundleCore.Fiber

theorem cocycle_character_first (m : ContinuousHermitianMetric K.bundleCore.Fiber) :
    globalChernCharacterComponent K.bundleCore.Fiber m 1 =
      singularCohomologyRationalization X 2 (indexChern K) :=
  line_character_first K.bundleCore.Fiber m (line_rank K.bundleCore.Fiber)

end Cocycle
end IndexInterop
