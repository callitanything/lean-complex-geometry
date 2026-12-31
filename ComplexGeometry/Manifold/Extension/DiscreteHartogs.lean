module

public import ComplexGeometry.Manifold.Extension.Hartogs
import all ComplexGeometry.Manifold.Extension.Hartogs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Topology.DiscreteSubset

/-!
# Discrete subsets in dimension at least two

Each point admits centered coordinates with two distinguished components
that vanish on the subset within the coordinate neighborhood.
-/

public section

open Function Module Set IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HasCodimTwoCharts

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem of_isDiscrete {S : Set X} (hd : 2 ≤ finrank ℂ E) (hS : IsDiscrete S) :
    HasCodimTwoCharts E S := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  let n := finrank ℂ E - 1
  let P := ℂ × (Fin n → ℂ)
  have he : finrank ℂ E = finrank ℂ P := by
    simp [P,finrank_prod,n]
    omega
  let e : E ≃L[ℂ] P := ContinuousLinearEquiv.ofFinrankEq he
  intro a ha
  obtain ⟨V,hV,hVeq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hS a ha
  have hav : a ∈ V ∩ S := by rw [hVeq]; exact mem_singleton a
  let c := (chartAt E a).transHomeomorph
    ((Homeomorph.subRight (chartAt E a a)).trans e.toHomeomorph)
  let d := c.restrOpen V hV
  refine ⟨n,d,⟨0,by dsimp [n]; omega⟩,⟨mem_chart_source E a,hav.1⟩,?_,?_,?_⟩
  · intro x hx
    have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a) x :=
      contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hx.1
    have hm : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, P) ∞ e (chartAt E a x - chartAt E a a) :=
      contMDiffAt_iff_contDiffAt.mpr e.contDiff.contDiffAt
    have ht : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (fun v ↦ v - chartAt E a a) (chartAt E a x) :=
      contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.sub contDiffAt_const)
    have hh := hm.comp x (ht.comp x hc)
    exact hh.contMDiffWithinAt
  · intro z hz
    have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (chartAt E a).symm
        (e.symm z + chartAt E a a) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hz.1
    have hh : ContMDiffAt 𝓘(ℂ, P) 𝓘(ℂ, E) ∞ (fun p ↦ e.symm p + chartAt E a a) z :=
      contMDiffAt_iff_contDiffAt.mpr (e.symm.contDiff.contDiffAt.add contDiffAt_const)
    exact (hc.comp z hh).contMDiffWithinAt
  · intro x hx h
    have hx' : x ∈ V ∩ S := ⟨hx.2,h⟩
    rw [hVeq,mem_singleton_iff] at hx'
    have h0 : d x = 0 := by
      change e (chartAt E a x - chartAt E a a) = 0
      rw [hx', sub_self, map_zero]
    rw [h0]
    exact ⟨rfl,rfl⟩

theorem singleton (hd : 2 ≤ finrank ℂ E) (a : X) : HasCodimTwoCharts E {a} :=
  of_isDiscrete hd (Set.subsingleton_singleton.isDiscrete)

end ComplexGeometry.HasCodimTwoCharts
