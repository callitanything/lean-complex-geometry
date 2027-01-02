module

import ComplexGeometry.Surface.Intersection.Local.IntersectionSymmetry
import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDivisor
import ComplexGeometry.Curve.Degree.DegreeReparametrization
import ComplexGeometry.Manifold.Embedding.EmbeddingLift
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection

/-!
# Symmetry and independence of parametrizations for smooth curves

On distinct curves the equality of the local orders can be summed
over the same finite set of image points. For a coincident component
the degree is unchanged under the induced biholomorphism.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B C : Type} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : B → M} {j : C → M} (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hei : Topology.IsEmbedding i)
  (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hej : Topology.IsEmbedding j)
  [CompactSpace B] [T2Space B] [ConnectedSpace B]
  [CompactSpace C] [T2Space C] [ConnectedSpace C]
  (hdi : ∀ b, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
  (hdj : ∀ c, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j c))

include hei hej hdi hdj

theorem LineCocycle.degreeOnCurve_eq_of_range_eq {ι : Type*} (L : LineCocycle E M ι)
    (he : range i = range j) : L.degreeOnCurve hi = L.degreeOnCurve hj := by
  obtain ⟨p,hp⟩ := exists_equiv_of_range_eq_embedding hi hei hdi hj hdj hej he.symm
  subst j
  exact (L.degreeOnCurve_comp_equiv hi p).symm

namespace IsSmoothHypersurface

variable (D : IsSmoothHypersurface ℂ E (range j)) (A : IsSmoothHypersurface ℂ E (range i))

/-- Embedded parametrizations with the same image have the same self-intersection. -/
theorem selfIntersection_eq_of_range_eq (he : range i = range j) :
    A.selfIntersection hi = D.selfIntersection hj := by
  have hs := (congrArg (LineCocycle.IsDefiningSection (D.canonicalSection)) he).mpr
    (D.isDefiningSection)
  rw [selfIntersection,A.intersectionWith_eq hi hs]
  exact LineCocycle.degreeOnCurve_eq_of_range_eq hi hei hj hej hdi hdj (D.line) he

/-- The intersection numbers of two compact embedded smooth curves are symmetric. -/
theorem intersectionWith_comm :
    D.intersectionWith hi = A.intersectionWith hj := by
  by_cases he : range i = range j
  · have hs := (congrArg (LineCocycle.IsDefiningSection (A.canonicalSection)) he).mp
      (A.isDefiningSection)
    rw [D.intersectionWith_eq hi hs]
    exact LineCocycle.degreeOnCurve_eq_of_range_eq hi hei hj hej hdi hdj (A.line) he
  have hi' : ¬ range i ⊆ range j := fun h ↦
    he (range_eq_of_subset_immersion hj hej hdj hi hdi h)
  have hj' : ¬ range j ⊆ range i := fun h ↦
    he (range_eq_of_subset_immersion hi hei hdi hj hdj h).symm
  rw [D.intersectionWith_eq_sum hi hi',A.intersectionWith_eq_sum hj hj']
  have hf (b : B) (hb : b ∈ (D.finite_preimage hi hi').toFinset) :
      ∃ c, j c = i b := (D.finite_preimage hi hi').mem_toFinset.mp hb
  choose f hf using hf
  apply Finset.sum_bij f
  · intro b hb
    exact (A.finite_preimage hj hj').mem_toFinset.mpr (show j (f b hb) ∈ range i from ⟨b,(hf b hb).symm⟩)
  · intro b hb b' hb' hh
    exact hei.injective ((hf b hb).symm.trans ((congrArg j hh).trans (hf b' hb')))
  · intro c hc
    obtain ⟨b,hb⟩ := ((A.finite_preimage hj hj').mem_toFinset.mp hc : j c ∈ range i)
    have hmem : b ∈ (D.finite_preimage hi hi').toFinset :=
      (D.finite_preimage hi hi').mem_toFinset.mpr (show i b ∈ range j from ⟨c,hb.symm⟩)
    exact ⟨b,hmem,hej.injective ((hf b hmem).trans hb)⟩
  · intro b hb
    rw [intersectionOrder_comm hi hei hj hej D A (hdi b) (hdj (f b hb)) (hf b hb).symm]

end IsSmoothHypersurface

end ComplexGeometry
