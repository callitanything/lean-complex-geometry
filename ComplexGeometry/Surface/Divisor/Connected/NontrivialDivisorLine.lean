module

import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Surface.Divisor.Connected.ConnectedDivisorSections
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations

/-!
# A nontrivial line of multidegree zero forces positive arithmetic genus
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {ι : Type u} {κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} {f : K.Hom L}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2) (A : LineCocycle E X ν)

namespace LineCocycle

namespace IsCompactDivisor

include D d

open CategoryTheory

variable (hc : D.IsNumericallyConnected d)
  (hz : ∀ j : ↥(divisorComponents s), (D.componentDivisor j).degree d A = 0)

include hc hz

theorem finrank_zero_iff_not_trivial :
    finrank ℂ (moduleCohomology (divisorModule s A) 0) = 0 ↔
      ¬ Nonempty (divisorStructureModule s ≅ divisorModule s A) := by
  have H := isDivisorLine_divisorModule A s
  have hd : ∀ i, D.multidegree d H i ≤ 0 := by
    intro i
    rw [D.multidegree_divisorModule i d,← D.degree_component i d]
    exact (hz i).le
  have h := hc.finrank_le_one D d H hd
  rw [← hc.finrank_eq_one_iff D d H hd]
  omega

theorem arithmeticGenus_pos_of_nontrivial
    (hn : ¬ Nonempty (divisorStructureModule s ≅ divisorModule s A)) :
    1 ≤ arithmeticGenus s := by
  have h0 := (D.finrank_zero_iff_not_trivial d A hc hz).mpr hn
  have h := D.riemannRoch d A
  have he : D.degree d A = 0 := by
    let := D.finite.fintype
    rw [D.degree_eq_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← D.degree_component j d,hz,mul_zero]
  rw [h0,he] at h
  omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
