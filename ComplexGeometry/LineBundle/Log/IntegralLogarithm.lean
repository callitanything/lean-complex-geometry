module

public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
import ComplexGeometry.LineBundle.Log.Section.SectionLogComparison
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp

/-!
# An integral lift for the logarithms of a trivial line
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (u : L.LogAtlas)
  [T2Space M] [ParacompactSpace M]

/-- Taking a frame and comparing its local logarithms retains the
integral class, before any change of coefficients. -/
theorem holomorphicClass_mem_integralRange_of_isTrivial (h : L.IsTrivial) :
    u.holomorphicClass ∈ (singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom 1).range := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨logs⟩ := u.nonempty_sectionLogs_of_section (V := ⊤) t (fun x _ ↦ ht x)
  let : ParacompactSpace (⊤ : Opens M) := (Homeomorph.Set.univ M).paracompactSpace_iff.mpr inferInstance
  let j : M → (⊤ : Opens M) := fun x ↦ ⟨x, by simp⟩
  have hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) j).mp contMDiff_id
  refine ⟨singularPullback ℤ ⟨j, hj.continuous⟩ 1 logs.singularClass, ?_⟩
  rw [singularToHolomorphic_pullback hj, logs.singularToHolomorphic_singularClass,
    ← holomorphicCohomologyPullback_comp (contMDiff_subtypeVal (U := (⊤ : Opens M))) hj]
  exact holomorphicCohomologyPullback_id u.holomorphicClass

end LineCocycle.LogAtlas

end ComplexGeometry
