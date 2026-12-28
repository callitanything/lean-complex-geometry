module

public import ComplexGeometry.Surface.Exceptional.RationalIntersection
public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDivisor
public import ComplexGeometry.Manifold.Embedding.EmbeddingLift

/-!
# The two possible intersections of exceptional curves

The canonical line has degree minus one on each exceptional curve. If
two such curves meet without coinciding, their sum has nonnegative
intersection with both components.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

namespace IsExceptionalCurveOfFirstKind

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [FiniteDimensional ℂ E] {i j : RiemannSphere → X}
  (C : IsExceptionalCurveOfFirstKind E i) (D : IsExceptionalCurveOfFirstKind E j)
  (hd : Module.finrank ℂ E = 2)

include C hd in
theorem canonical_degree :
    (canonicalLine E X).degreeOnCurve C.holomorphic = -1 := by
  have ha := C.toIsEmbeddedRationalCurve.adjunction_degree hd
  rw [(C.toIsEmbeddedRationalCurve.exceptional_iff hd).mp C] at ha
  omega

include C hd in
theorem intersectionWith_self (e : E ≃ₗ[ℂ] ℂ × ℂ) :
    (C.toIsEmbeddedRationalCurve.isSmoothHypersurface hd).intersectionWith C.holomorphic e = -1 :=
  ((C.toIsEmbeddedRationalCurve.isSmoothHypersurface hd).intersectionWith_eq_of_equiv
    C.holomorphic e _).trans ((C.toIsEmbeddedRationalCurve.exceptional_iff hd).mp C)

include C D hd in
theorem intersectionWith_pos_of_mem (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hne : range i ≠ range j) {x : X} (hx : x ∈ range i) (hy : x ∈ range j) :
    0 < (C.toIsEmbeddedRationalCurve.isSmoothHypersurface hd).intersectionWith D.holomorphic e := by
  have hn : ¬ range j ⊆ range i := fun h ↦
    hne (range_eq_of_subset_immersion C.holomorphic C.embedding C.immersion
      D.holomorphic D.immersion h).symm
  exact ((C.toIsEmbeddedRationalCurve.isSmoothHypersurface hd).intersectionWith_pos_iff
    e D.holomorphic hn).mpr ⟨x,hx,hy⟩

end IsExceptionalCurveOfFirstKind

end ComplexGeometry
