module

import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownRegular
import ComplexGeometry.Surface.Exceptional.ExceptionalImage
public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A point blow-down preserves disjoint exceptional curves
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace IsPointBlowdown

section

variable {X Y : Type*} {p : X → Y} {S : Set X}
  (he : ∀ x y, p x = p y ↔ x = y ∨ x ∈ S ∧ y ∈ S)

include he in
theorem mem_range_comp_iff_of_disjoint {A : Type*} {j : A → X}
    (h : Disjoint S (range j)) (x : X) : p x ∈ range (p ∘ j) ↔ x ∈ range j := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,((he _ x).mp hz).resolve_right fun u ↦
      Set.disjoint_left.mp h u.1 (mem_range_self z)⟩
  · exact fun ⟨z,hz⟩ ↦ ⟨z,congrArg p hz⟩

end

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {p : X → Y}
  {S : Set X} (hp : IsPointBlowdown E p)
  (he : ∀ x y, p x = p y ↔ x = y ∨ x ∈ S ∧ y ∈ S)

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
include hp he in
theorem isLocalDiffeomorphAt_of_notMem {x : X} (hx : x ∉ S) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p x :=
  (hp.isLocalDiffeomorphAt_iff x).mpr fun y hy ↦
    ((he y x).mp hy).resolve_right fun h ↦ hx h.2

include hp he in
theorem exceptional_of_disjoint [FiniteDimensional ℂ E] (hd : Module.finrank ℂ E = 2)
    {j : RiemannSphere → X} (D : IsExceptionalCurveOfFirstKind E j)
    (h : Disjoint S (range j)) :
    IsExceptionalCurveOfFirstKind E (p ∘ j) := by
  apply D.comp_of_unramified hp.isModificationOffFinite.holomorphic _ _ hd
  · exact fun z ↦ hp.isLocalDiffeomorphAt_of_notMem he
      (fun hz ↦ Set.disjoint_left.mp h hz (mem_range_self z))
  · exact fun x hx y _ heq ↦ ((he x y).mp heq).resolve_right fun u ↦
      Set.disjoint_left.mp h u.1 hx

end IsPointBlowdown

end ComplexGeometry
