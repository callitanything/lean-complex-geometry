module

import ComplexGeometry.Topology.Thom.ThomPropagation
public import TauCeti.Topology.VectorBundle.EulerClass

/-!
# A single fiber detects cohomology of a Thom pair in the rank degree
-/

public section

open Bundle CategoryTheory AlgebraicTopology TauCeti Module Set Topology

universe u

namespace ComplexGeometry

variable {B : Type u} [TopologicalSpace B]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {k : Type*} [CommRing k] [Linear k (ModuleCat.{u} k)]
  {R M : ModuleCat.{u} k} [Module.Projective k R]

variable {E : B → Type u} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E]
  [VectorBundle ℝ F E] [LocallyPathConnectedSpace B]

theorem injective_fiber_restriction_thomPair [PreconnectedSpace B] (b : B) :
    Function.Injective (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (fiberThomPairMap F E b) (finrank ℝ F)) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  apply singularCohomology_thomPair_ext
  intro x
  rw [map_zero]
  exact (thomPair_fiber_vanish_locallyConstant a).apply_eq_of_preconnectedSpace b x ▸ ha

/-- A Thom class spans in the rank degree over a connected base. -/
theorem exists_smul_thomClass [ConnectedSpace B]
    {t : (thomPair F E).singularCohomology R k M (finrank ℝ F)}
    (ht : IsThomClass F E t)
    (a : (thomPair F E).singularCohomology R k M (finrank ℝ F)) :
    ∃ c : k, c • t = a := by
  obtain ⟨b⟩ := ConnectedSpace.toNonempty (α := B)
  let f := TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
    (fiberThomPairMap F E b) (finrank ℝ F)
  have hm : f a ∈ Submodule.span k {f t} := by
    rw [show Submodule.span k {f t} = ⊤ from (isThomClass_iff.mp ht).2 b]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨c, injective_fiber_restriction_thomPair b ?_⟩
  rw [map_smul]
  exact hc

end ComplexGeometry
