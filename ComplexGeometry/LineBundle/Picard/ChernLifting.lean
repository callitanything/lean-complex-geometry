module

import ComplexGeometry.LineBundle.Chern.Lifting
public import ComplexGeometry.LineBundle.Chern.Comparison
import ComplexGeometry.LineBundle.Exponential.Range
public import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# The integral Chern map under vanishing of the first two structure cohomology groups
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]

open ANNS.AlgebraicTopology

variable (E M)

open Singular

theorem LineCocycle.surjective_firstChernLift (h : Subsingleton (holomorphicCohomology E M 2)) :
    Surjective (fun L : LineCocycle E M M ↦ L.firstChernLift) := by
  intro a
  obtain ⟨L,hL⟩ := LineCocycle.surjective_firstChern E M h (integralCohomologyEquiv M 2 a)
  exact ⟨L,(integralCohomologyEquiv M 2).injective
    (L.integralCohomologyEquiv_firstChernLift.trans hL)⟩

namespace PicardGroup

theorem surjective_firstChern (h : Subsingleton (holomorphicCohomology E M 2)) :
    Surjective (firstChern E M) := by
  intro a
  obtain ⟨L,hL⟩ := LineCocycle.surjective_firstChern E M h a.toAdd
  exact ⟨L.picardClass,(firstChern_picardClass L).trans (congrArg Multiplicative.ofAdd hL)⟩

theorem injective_firstChern (h : Subsingleton (holomorphicCohomology E M 1)) :
    Injective (firstChern E M) := by
  apply (injective_iff_map_eq_one (firstChern E M)).mpr
  intro a ha
  have hc : chernClass a = 0 := congrArg Multiplicative.toAdd ha
  obtain ⟨x,rfl⟩ := (mem_range_exponentialClass_iff a).mpr hc
  rw [h.elim x 0,exponentialClass_zero]

theorem bijective_firstChern (h₁ : Subsingleton (holomorphicCohomology E M 1))
    (h₂ : Subsingleton (holomorphicCohomology E M 2)) : Bijective (firstChern E M) :=
  ⟨injective_firstChern E M h₁,surjective_firstChern E M h₂⟩

end PicardGroup

end ComplexGeometry
