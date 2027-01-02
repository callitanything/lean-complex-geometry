module

import ComplexGeometry.Surface.AlgebraicDimension.FiberProportionality
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.LinearSeries.SeparatingPair

/-!
# Maps to compact curves are constant on connected fibers in algebraic dimension one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (ha : algebraicDimension E X ≤ 1)

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q)

include hp ha hq

omit [T2Space X] [CompactSpace X] in
theorem subsingleton_image_of_vertical_irreducible (hn : ∃ w, p w ≠ b)
    {Z : Set X} (hZ : IsIrreducibleAnalyticSubset E Z) (hz : ∀ x ∈ Z, p x = b) :
    (q '' Z).Subsingleton := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  by_contra h
  obtain ⟨L,s,t,hs,hsy,ht⟩ := exists_separating_sections_curve h
  obtain ⟨c,hc⟩ := proportional_on_fiber_of_algebraicDimension_le_one hp b ha hn hZ hz
    (v := L.pullbackSections hq t) ⟨x,hx,ht⟩ (L.pullbackSections hq s)
  have h0 : c = 0 := (mul_eq_zero.mp ((hc x hx).symm.trans hs)).resolve_right ht
  apply hsy
  exact (hc y hy).trans (by rw [h0,zero_mul])

omit [T2Space X] in
theorem finite_image_fiber_of_algebraicDimension_le_one (hn : ∃ w, p w ≠ b) :
    (q '' (p ⁻¹' {b})).Finite := by
  have D := compact_fiberDivisorSection hp b hp.continuous.isProperMap hn
  let J := ↥(divisorComponents (fiberDivisorSection hp b))
  let : Finite J := D.finite
  have hfin : (⋃ j : J, q '' j.val).Finite :=
    Set.finite_iUnion fun j ↦ (subsingleton_image_of_vertical_irreducible hp b ha hq hn
      (IsCompactDivisor.irreducible j) (fun y hy ↦ (fiberDivisorSection_zero_iff hp b y).mp
        (IsCompactDivisor.component_zero j hy))).finite
  apply hfin.subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨j,hj⟩ := D.exists_component ((fiberDivisorSection_zero_iff hp b x).mpr hx)
  exact Set.mem_iUnion.mpr ⟨j,x,hj,rfl⟩

omit [T2Space X] in
theorem eq_of_same_fiber_of_algebraicDimension_le_one (hc : ∀ z, IsConnected (p ⁻¹' {z}))
    {x y : X} (he : p x = p y) : q x = q y := by
  let := infinite_curve B
  obtain ⟨c,hc'⟩ := exists_ne (p y)
  obtain ⟨w,hw⟩ := (hc c).nonempty
  have hf := finite_image_fiber_of_algebraicDimension_le_one hp (p y) ha hq
    ⟨w,(show p w = c from hw).trans_ne hc'⟩
  have hi := ((hc (p y)).isPreconnected.image q hq.continuous.continuousOn)
  exact hi.isDiscrete_iff_subsingleton.mp hf.isDiscrete ⟨x,he,rfl⟩ ⟨y,rfl,rfl⟩

end ComplexGeometry
