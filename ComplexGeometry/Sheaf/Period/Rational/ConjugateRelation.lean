module

import ComplexGeometry.Algebra.LinearMap.ConjugateRelation
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence

/-!
# A period relation and its conjugate
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
open scoped ComplexConjugate

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [CompactSpace X] [T2Space X]

theorem exists_independent_conjugate_relation {ι : Type} [Fintype ι]
    {v : ι → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hq : finrank ℂ (holomorphicCohomology E X 1) < Fintype.card ι) :
    ∃ u : ι → ℂ, u ≠ 0 ∧ (∑ i, u i • rationalToHolomorphic E X 1 (v i)) = 0 ∧
      LinearIndependent ℂ ![u,fun i ↦ conj (u i)] := by
  let : FiniteDimensional ℂ (holomorphicCohomology E X 1) :=
    (isCoherent_structureSheaf (E := E) (M := X)).finiteDimensional_cohomology 1
  have h : ¬ LinearIndependent ℂ (fun i ↦ rationalToHolomorphic E X 1 (v i)) :=
    fun hi ↦ hq.not_ge hi.fintype_card_le_finrank
  obtain ⟨u,hu,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  have hn : u ≠ 0 := fun he ↦ hj (congrFun he j)
  exact ⟨u,hn,hu,linearIndependent_relation_conj
    (realIndependent_rationalToHolomorphic E hv) hn hu⟩

end ComplexGeometry
