module

import ComplexGeometry.LineBundle.Log.Period.LogPeriodLifts
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# The class of logarithms on a trivial line is a rational period
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  [T2Space M] [ParacompactSpace M] (u : L.LogAtlas)

/-- Taking logarithms of a global frame gives an integral class.
We retain its rational image for countability arguments. -/
theorem holomorphicClass_mem_range_of_isTrivial (h : L.IsTrivial) :
    u.holomorphicClass ∈ LinearMap.range (rationalToHolomorphic E M 1) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨logs⟩ := u.nonempty_sectionLogs_of_section (V := ⊤) t (fun x _ ↦ ht x)
  let : ParacompactSpace (⊤ : Opens M) := (Homeomorph.Set.univ M).paracompactSpace_iff.mpr inferInstance
  let j : M → (⊤ : Opens M) := fun x ↦ ⟨x, by simp⟩
  have hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff (⊤ : Opens M) j).mp contMDiff_id
  let α := Singular.withRationalCoefficients (⊤ : Opens M) 1 logs.singularClass
  refine ⟨TopCat.singularCohomologyMap (TopCat.ofHom ⟨j, hj.continuous⟩) 1 α, ?_⟩
  rw [rationalToHolomorphic_pullback hj, logs.rationalToHolomorphic_singularClass,
    ← holomorphicCohomologyPullback_comp (contMDiff_subtypeVal (U := (⊤ : Opens M))) hj]
  exact holomorphicCohomologyPullback_id u.holomorphicClass

end LineCocycle.LogAtlas

end ComplexGeometry
