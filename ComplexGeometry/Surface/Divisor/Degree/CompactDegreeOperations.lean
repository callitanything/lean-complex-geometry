module

public import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
import ComplexGeometry.Surface.Divisor.Connected.NumericalConnectedness
import ComplexGeometry.Divisor.Component.NegativeRestriction

/-!
# Additivity in the ambient line and computation on a single reduced component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)

theorem degree_tensor (K : LineCocycle E X κ) (N : LineCocycle E X ν) :
    D.degree d (K.tensor N) = D.degree d K + D.degree d N := by
  let := D.finite.fintype
  simp only [D.degree_eq_sum,degreeOnCurve_tensor,mul_add,Finset.sum_add_distrib]

theorem degree_power (K : LineCocycle E X κ) (m : ℤ) :
    D.degree d (K.power m) = m * D.degree d K := by
  let := D.finite.fintype
  simp only [D.degree_eq_sum,degreeOnCurve_power,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

theorem degree_homLine (K : LineCocycle E X κ) (N : LineCocycle E X ν) :
    D.degree d (K.homLine N) = D.degree d N - D.degree d K := by
  rw [homLine,D.degree_tensor,D.degree_power]
  ring

theorem degree_eq_zero_of_trivial (h : K.IsTrivial) : D.degree d K = 0 := by
  obtain ⟨t,ht⟩ := h
  let := D.finite.fintype
  rw [D.degree_eq_sum]
  apply Finset.sum_eq_zero
  intro j _
  let p := (D.normalization j d).holomorphic
  have he : (K.pullback p).IsTrivial := ⟨K.pullbackSections p t,fun _ ↦ ht _⟩
  rw [degreeOnCurve,he.degree_eq_zero,mul_zero]

theorem degree_eq_of_iso {N : LineCocycle E X ν} (f : K.Iso N) :
    D.degree d K = D.degree d N := by
  let := D.finite.fintype
  rw [D.degree_eq_sum,D.degree_eq_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    congrArg ((D.weight j : ℤ) * ·) (f.pullback (D.normalization j d).holomorphic).degree_eq

theorem degree_of_reduced (hr : L.IsReducedSection s S)
    (hi : IsIrreducibleAnalyticSubset E S) (Y : CompactNormalization E S)
    (K : LineCocycle E X κ) :
    D.degree d K = K.degreeOnCurve Y.holomorphic := by
  classical
  have he : {x | s.val x = 0} = S := Set.ext hr.eq_zero_iff
  subst S
  let j : ↥(divisorComponents s) :=
    ⟨_,D.hypersurface.mem_components_of_irreducible D.hypersurface hi (Subset.refl _)⟩
  let := D.finite.fintype
  rw [D.degree_eq_sum,Finset.sum_eq_single j,D.weight_of_reduced j hr,Int.natCast_one,one_mul]
  · exact (D.normalization j d).degree_eq d D.hypersurface Y.isNormalization K
  · intro i _ hne
    exact (hne (Subtype.ext (Subset.antisymm i.property.1.2
      (i.property.2 ⟨hi,Subset.refl _⟩ i.property.1.2)))).elim
  · simp

theorem degree_component (K : LineCocycle E X κ) :
    (D.componentDivisor C).degree d K = K.degreeOnCurve (D.normalization C d).holomorphic :=
  (D.componentDivisor C).degree_of_reduced d (D.component C).isReduced_reducedSection
    C.property.1.1 (D.normalization C d) K

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
