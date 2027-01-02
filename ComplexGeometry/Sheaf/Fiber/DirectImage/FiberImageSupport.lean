module

import ComplexGeometry.Sheaf.Cohomology.Compact.CompactSupportCohomology
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import Oka.SupportDirect
public import ComplexGeometry.Sheaf.Support.DiscreteStalks

/-!
# Direct images of a module supported on a single fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open Oka.Grauert

theorem subsingleton_moduleStalk_of_notMem_support (x : M) (hx : x ∉ moduleSupport A) :
    Subsingleton (moduleStalk A x) := by
  obtain ⟨U,hU,h⟩ := not_not.mp hx
  have hz (v : moduleStalk A x) : v = 0 := by
    obtain ⟨V,i,hv,t,rfl⟩ := exists_moduleGerm v hU
    rw [h i t,map_zero]
  exact ⟨fun u v ↦ (hz u).trans (hz v).symm⟩

variable [T1Space N] {b : N}
  (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x))

include hs

/-- Support on one fiber gives support at one point in every derived degree. -/
theorem subsingleton_higherDirectImage_stalk_off_fiber (q : ℕ) (y : N) (hy : y ≠ b) :
    Subsingleton (moduleStalk (higherDirectImage hp A q) y) := by
  have he : p '' moduleSupport A ⊆ {b} := by
    rintro _ ⟨x,hx,rfl⟩
    exact (moduleSupport_subset_of_stalk (isClosed_singleton.preimage hp.continuous)
      (show ∀ x ∉ p ⁻¹' {b}, Subsingleton (moduleStalk A x) from hs)) hx
  apply subsingleton_moduleStalk_of_notMem_support
  exact fun hx ↦ hy (support_direct_le (holomorphicFunctionsMap hp).ringMap A q
    isClosed_singleton he hx)

theorem subsingleton_pushforward_stalk_off_fiber (y : N) (hy : y ≠ b) :
    Subsingleton (moduleStalk ((holomorphicPushforward hp).obj A) y) := by
  let e := higherDirectImageZeroIso hp A
  have := subsingleton_higherDirectImage_stalk_off_fiber hp hs 0 y hy
  exact (surjective_moduleStalkMap y e.hom).subsingleton

theorem discreteStalkSupport_pushforward_of_fiber :
    HasDiscreteStalkSupport ((holomorphicPushforward hp).obj A) :=
  hasDiscreteStalkSupport_of_finite (finite_singleton b)
    (subsingleton_pushforward_stalk_off_fiber hp hs)

end ComplexGeometry
