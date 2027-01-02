module

import ComplexGeometry.Surface.Divisor.Connected.NontrivialDivisorLine
import ComplexGeometry.Surface.Elliptic.Adjunction.AdjointEuler
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Cohomology.Euler.ThreeTerms
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations

/-!
# Restriction of a line bundle to a numerically connected divisor of arithmetic genus one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open CategoryTheory Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {A : LineCocycle E X ν} {s : L.sections}
  (d : finrank ℂ E = 2)
  (D : IsCompactDivisor s) (K : LineCocycle E X κ)

include D

/-- A bound valid on the full divisor, also when the different parts
of its support have no points in common. -/
theorem finrank_one_le_ambient :
    finrank ℂ (moduleCohomology (divisorModule s K) 1) ≤
      finrank ℂ (K.cohomology 1) + finrank ℂ ((L.homLine K).cohomology 2) := by
  let S := divisorSequence s K
  let : FiniteDimensional ℂ (moduleCohomology S.X₂ 1) := K.finiteDimensional_cohomology 1
  let : FiniteDimensional ℂ (moduleCohomology S.X₃ 1) := finiteDimensional_divisorModule s K 1
  let : FiniteDimensional ℂ (moduleCohomology S.X₁ 2) := (L.homLine K).finiteDimensional_cohomology 2
  exact finrank_quotient_one_le (S := S) (shortExact_divisorSequence K D.dense)

variable (hc : D.IsNumericallyConnected d) (hg : arithmeticGenus s = 1)

include hc hg

/-- A strict drop in the second dimension forces triviality on the
divisor if the restricted line has multidegree zero. -/
theorem trivial_of_drop_two
    (hz : ∀ j, (D.componentDivisor j).degree d K = 0)
    (hlt : finrank ℂ (K.cohomology 2) < finrank ℂ ((L.homLine K).cohomology 2)) :
    Nonempty (divisorStructureModule s ≅ divisorModule s K) := by
  by_contra hn
  have h0 := (D.finrank_zero_iff_not_trivial d K hc hz).mpr hn
  have he : D.degree d K = 0 := by
    let := D.finite.fintype
    rw [D.degree_eq_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← D.degree_component j d,hz,mul_zero]
  have hh : Subsingleton (moduleCohomology (divisorSequence s K).X₃ 1) :=
    D.subsingleton_cohomology_one d K hg he h0
  have hi : Injective (moduleCohomologyMap 2 (contractSection s K).moduleMap) := by
    apply (LinearMap.injective_iff_eq_zero_of_exact
      (moduleCohomologyδ_exact (shortExact_divisorSequence K D.dense) 1)).mpr
    ext z
    rw [hh.elim z 0,map_zero,LinearMap.zero_apply]
  let := K.finiteDimensional_cohomology 2
  exact hlt.not_ge (LinearMap.finrank_le_finrank_of_injective hi)

/-- The nonzero class in degree one on the divisor lifts when the
second cohomology after subtraction vanishes. -/
theorem finrank_one_pos_of_trivial
    (he : Nonempty (divisorStructureModule s ≅ divisorModule s K))
    (hz : Subsingleton ((L.homLine K).cohomology 2)) :
    0 < finrank ℂ (K.cohomology 1) := by
  have hs : Surjective (moduleCohomologyMap 1 (divisorProjection s K)) :=
    fun v ↦ (moduleCohomologyMap_exact_δ (shortExact_divisorSequence K D.dense) 1 v).mp
      (hz.elim _ _)
  let := K.finiteDimensional_cohomology 1
  have h := LinearMap.finrank_le_finrank_of_surjective hs
  have h₁ : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1 := by
    exact_mod_cast (D.finrank_structure_one d hc).trans hg
  rw [← (moduleCohomologyEquiv 1 he.some).finrank_eq,h₁] at h
  exact h

end ComplexGeometry.LineCocycle.IsCompactDivisor
