module

import ComplexGeometry.Surface.Normalization.IrreducibleGenus
public import ComplexGeometry.Surface.Exceptional.RationalIntersection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Divisor.Reduced.ReducedDivision
import ComplexGeometry.Surface.Adjunction.ArithmeticAdjunction
import ComplexGeometry.Surface.Normalization.ConnectedNormalization
import ComplexGeometry.Surface.Normalization.Euler
import ComplexGeometry.Surface.Normalization.Genus
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Relative minimality and the canonical degree of a component of negative square
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle RiemannSphere
open scoped RiemannSphere

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {p : X → B} {b : B} {S : Set X} {ι : Type*}
  {L : LineCocycle E X ι} {s : L.sections}

/-- No exceptional curve of the first kind is contained in a fiber.
Regularity and dimension hypotheses on the map are imposed separately. -/
def IsRelativelyMinimal (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X B : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
    (p : X → B) : Prop :=
  ∀ i : RiemannSphere → X, IsExceptionalCurveOfFirstKind E i → ∀ b : B, ¬ ∀ y, p (i y) = b

theorem IsMinimalSurface.isRelativelyMinimal (h : IsMinimalSurface E X) (p : X → B) :
    IsRelativelyMinimal E p :=
  fun i hi ↦ (h.no_exceptional i hi).elim

variable [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

namespace LineCocycle.IsReducedSection

include d

theorem selfIntersection_of_rational {i : RiemannSphere → X}
    (hr : L.IsReducedSection s (range i)) (hi : IsEmbeddedRationalCurve E i) :
    L.intersectionNumber d L = hi.selfIntersection d := by
  have hc : IsIrreducibleAnalyticSubset E (range i) :=
    (hi.isCurveNormalization.connectedSpace_iff_irreducible d hr.isAnalyticHypersurface).mp
      inferInstance
  have hzero := (hr.arithmeticGenus_eq_zero_iff_rational d hc).mpr ⟨i,hi,rfl⟩
  have h := arithmeticGenus_adjunction d hr.dense_nonzero
  have hdeg : (canonicalLine E X).intersectionNumber d L =
      (canonicalLine E X).degreeOnCurve hi.holomorphic :=
    hi.isCurveNormalization.intersectionNumber_eq_degree d hr _
  have hadj := hi.adjunction_degree d
  omega

theorem exists_exceptional_of_neg (hr : L.IsReducedSection s S)
    (hc : IsIrreducibleAnalyticSubset E S) (hs : L.intersectionNumber d L < 0)
    (hk : (canonicalLine E X).intersectionNumber d L < 0) :
    ∃ i : RiemannSphere → X, IsExceptionalCurveOfFirstKind E i ∧ range i = S := by
  have h := arithmeticGenus_adjunction d hr.dense_nonzero
  have hg := hr.arithmeticGenus_nonneg_of_irreducible d hc
  have hn : L.intersectionNumber d L = -1 := by omega
  obtain ⟨i,hi,rfl⟩ := (hr.arithmeticGenus_eq_zero_iff_rational d hc).mp (by omega)
  exact ⟨i,(hi.exceptional_iff d).mpr ((hr.selfIntersection_of_rational d hi).symm.trans hn),rfl⟩

theorem canonical_nonneg_of_vertical (hr : L.IsReducedSection s S)
    (hc : IsIrreducibleAnalyticSubset E S) (hs : L.intersectionNumber d L < 0)
    (hm : IsRelativelyMinimal E p) (hv : ∀ x ∈ S, p x = b) :
    0 ≤ (canonicalLine E X).intersectionNumber d L := by
  by_contra! hn
  obtain ⟨i,hi,rfl⟩ := hr.exists_exceptional_of_neg d hc hs hn
  exact hm i hi b (fun y ↦ hv _ ⟨y,rfl⟩)

end LineCocycle.IsReducedSection

end ComplexGeometry
