module

import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDivisor
import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import ComplexGeometry.Surface.Intersection.Local.LocalIntersection
import ComplexGeometry.Divisor.Hypersurface.Adjunction

/-!
# Transverse intersections of smooth curves

At an intersection point, contact order one is equivalent to the
two tangent images spanning the ambient tangent space. The first
parametrization need not be immersive away from that point.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsSmoothHypersurface

open LineCocycle

variable {B C : Type} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C]
  {i : B → M} {j : C → M} (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j)
  (D : IsSmoothHypersurface ℂ E (range j))
  (hdj : ∀ c, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j c))

include hj hdj

theorem intersectionOrder_eq_one_iff {b : B} {c : C} (he : i b = j c) :
    D.intersectionOrder hi b = 1 ↔
      (modelDifferential ℂ E i b).range ⊔ (modelDifferential ℂ E j c).range = ⊤ := by
  obtain ⟨e⟩ := D.nonempty_linearEquiv ⟨j c, mem_range_self c⟩
  let L := D.line
  let s := D.canonicalSection
  let a := L.indexAt (i b)
  let f := L.coeff s.val a
  have hf : IsRegularEquationAt E (range j) f (i b) :=
    (D.isDefiningSection).equation (L.mem_domain (i b))
  have hz : f (i b) = 0 := hf.zero_iff.mpr ⟨c,he.symm⟩
  let p := modelDifferential E ℂ f (i b)
  have hker : p.ker = (modelDifferential ℂ E j c).range := by
    change (sectionDifferential s (i b)).ker = _
    rw [he]
    exact (D.normalProjection hj hdj).ker c
  have hs : Surjective p := hf.surjective hz
  rw [D.intersectionOrder_eq hi hf,curveOrderAt_eq_one_iff_surjective
    (hf.regular.comp b (hi b)) hz,mfderiv_comp b
      (hf.regular.mdifferentiableAt (by simp)) ((hi b).mdifferentiableAt (by simp))]
  change Surjective (p.comp (modelDifferential ℂ E i b)) ↔ _
  rw [← LinearMap.range_eq_top,LinearMap.range_comp,
    LinearMap.map_eq_top_iff (LinearMap.range_eq_top.mpr hs),hker]

variable [T2Space B] [CompactSpace B] [ConnectedSpace B]

theorem intersectionWith_eq_ncard_of_transverse
    (ht : ∀ b c, i b = j c →
      (modelDifferential ℂ E i b).range ⊔ (modelDifferential ℂ E j c).range = ⊤) :
    D.intersectionWith hi = ((i ⁻¹' range j).ncard : ℤ) := by
  have hn : ¬ range i ⊆ range j := by
    intro h
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    obtain ⟨c,hc⟩ := h (mem_range_self b)
    have ho := (D.intersectionOrder_eq_top hi b).mpr
      (Eventually.of_forall fun z ↦ h (mem_range_self z))
    rw [(intersectionOrder_eq_one_iff hi hj D hdj hc.symm).mpr (ht b c hc.symm)] at ho
    simp at ho
  rw [D.intersectionWith_eq_sum hi hn]
  have ho (b : B) (hb : b ∈ (D.finite_preimage hi hn).toFinset) :
      ((D.intersectionOrder hi b).toNat : ℤ) = 1 := by
    obtain ⟨c,hc⟩ := ((D.finite_preimage hi hn).mem_toFinset.mp hb : i b ∈ range j)
    rw [(intersectionOrder_eq_one_iff hi hj D hdj hc.symm).mpr (ht b c hc.symm)]
    simp
  rw [Finset.sum_congr rfl ho,Set.ncard_eq_toFinset_card _ (D.finite_preimage hi hn)]
  simp

end ComplexGeometry.IsSmoothHypersurface
