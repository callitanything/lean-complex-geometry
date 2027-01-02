module

import ComplexGeometry.Surface.Elliptic.Nodal.NodalAdjointCohomology
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Surface.Divisor.Connected.NontrivialDivisorLine
import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeOperations
import ComplexGeometry.Surface.Elliptic.Adjunction.AdjointEuler
import ComplexGeometry.Surface.Normalization.SmoothNormalization

/-!
# Triviality of the adjoint restriction on a compact curve of arithmetic genus one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}
  [FiniteDimensional ℂ E] [T2Space X] {S : Set X} {ι : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (hr : L.IsReducedSection s S) (he : ∀ x, ExtendsEqualValues h.holomorphic x)

open CategoryTheory

namespace IsCurveNormalization

variable [CompactSpace B] [T2Space B]
  (ht : (((canonicalLine E X).tensor L).pullback h.holomorphic).IsTorsion)

include d hr he ht in
theorem trivial_adjoint_of_genus_one (D : IsCompactDivisor s)
    (hS : IsConnected S) (hn : D.IsNumericallyConnected d)
    (hg : arithmeticGenus s = 1)
    (hd : ∀ j : ↥(divisorComponents s), (D.componentDivisor j).degree d
      ((canonicalLine E X).tensor L) = 0) :
    Nonempty (divisorStructureModule s ≅ divisorModule s ((canonicalLine E X).tensor L)) := by
  by_contra hv
  have hz := (D.finrank_zero_iff_not_trivial d _ hn hd).mpr hv
  have hdeg : D.degree d ((canonicalLine E X).tensor L) = 0 := by
    let := D.finite.fintype
    rw [D.degree_eq_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [← D.degree_component j d,hd,mul_zero]
  have h₁ := D.subsingleton_cohomology_one d _ hg hdeg hz
  have hs := h.smooth_of_subsingleton_adjoint d hr he ht h₁
  have hf := D.finrank_adjoint_of_defining d (hr.isDefiningSection d hs) hS hn
  rw [hg,hz] at hf
  norm_num at hf

end IsCurveNormalization

end ComplexGeometry
