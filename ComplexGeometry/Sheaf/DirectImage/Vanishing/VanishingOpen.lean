module

import ComplexGeometry.Sheaf.Module.Local.FiniteModuleStalk
import ComplexGeometry.Sheaf.Stalk.StalkSection
public import ComplexGeometry.Sheaf.Module.Local.ModuleStalk

/-!
# The zero stalks of a finite type holomorphic module form an open set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer Oka.Stein.Thickening
open scoped moduleStalk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {x : X} {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

theorem eventually_subsingleton_moduleStalk (h : A.IsFiniteType)
    (hx : Subsingleton (moduleStalk A x)) : ∀ᶠ y in 𝓝 x, Subsingleton (moduleStalk A y) := by
  obtain ⟨U,hxU,I,hI,s,hs⟩ := generating h x
  have ht : ∀ᶠ y in 𝓝 x, ∀ i, sectionFamily A (s i) y = 0 := by
    apply eventually_all.mpr
    intro i
    have hz : IsStalkSectionAt (fun y ↦ (0 : moduleStalk A y)) x :=
      ⟨U,hxU,0,fun y hy ↦ map_zero _⟩
    exact (isStalkSectionAt_sectionFamily (s i) hxU).eventuallyEq hz (hx.elim _ _)
  filter_upwards [ht,U.isOpen.mem_nhds hxU] with y hy hyU
  have hz (v : moduleStalk A y) : v = 0 := by
    obtain ⟨a,rfl⟩ := exists_sum_moduleGerm hs hyU v
    apply Finset.sum_eq_zero
    intro i _
    rw [← sectionFamily_apply (s i) hyU, hy i, smul_zero]
  exact ⟨fun u v ↦ (hz u).trans (hz v).symm⟩

theorem isOpen_subsingleton_moduleStalk (h : A.IsFiniteType) :
    IsOpen {y | Subsingleton (moduleStalk A y)} :=
  isOpen_iff_mem_nhds.mpr fun _ hx ↦ eventually_subsingleton_moduleStalk h hx

end ComplexGeometry
