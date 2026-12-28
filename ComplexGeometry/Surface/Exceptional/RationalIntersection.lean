module

public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import ComplexGeometry.Surface.MinimalModel.MinimalSurface
public import ComplexGeometry.Curve.Sphere.LineBundle.Picard

/-!
# Self-intersection and exceptional curves of the first kind

For a smooth rational curve the divisor degree and the line in the
definition of an exceptional curve give equivalent tests.
-/

@[expose] public noncomputable section

open Function Module Set
open scoped ContDiff Manifold

namespace ComplexGeometry

open RiemannSphere
open scoped ComplexGeometry.RiemannSphere

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] {i : RiemannSphere → M}

namespace IsEmbeddedRationalCurve

variable (C : IsEmbeddedRationalCurve E i) (hd : finrank ℂ E = 2)

include C hd in
theorem isSmoothHypersurface : IsSmoothHypersurface ℂ E (range i) :=
  isSmoothHypersurface_of_closedEmbedding
    (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,hd]))
    C.holomorphic (C.holomorphic.continuous.isClosedEmbedding C.embedding.injective) C.immersion

/-- Degree of the line of this curve restricted to the same curve. -/
def selfIntersection : ℤ :=
  (C.isSmoothHypersurface hd).selfIntersection C.holomorphic
    (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,hd]))
    C.embedding

theorem selfIntersection_eq_degree_normal :
    C.selfIntersection hd = (normalLine C.holomorphic).degree :=
  (C.isSmoothHypersurface hd).selfIntersection_eq_degree_normal C.holomorphic _ C.embedding C.immersion

theorem adjunction_degree :
    (canonicalLine E M).degreeOnCurve C.holomorphic + C.selfIntersection hd = -2 := by
  unfold selfIntersection
  rw [(C.isSmoothHypersurface hd).adjunction_degree C.holomorphic _ C.embedding C.immersion,
    degree_canonicalLine]

theorem hasNormalDegree_selfIntersection : HasNormalDegree E i (C.selfIntersection hd) := by
  rw [C.hasNormalDegree_iff hd,C.selfIntersection_eq_degree_normal hd]
  exact picardClass_eq_pow_degree _

theorem selfIntersection_eq_iff (n : ℤ) :
    C.selfIntersection hd = n ↔ HasNormalDegree E i n := by
  refine ⟨fun h ↦ h ▸ C.hasNormalDegree_selfIntersection hd,
    fun hn ↦ C.normalDegree_unique hd (C.hasNormalDegree_selfIntersection hd) hn⟩

theorem exceptional_iff :
    IsExceptionalCurveOfFirstKind E i ↔ C.selfIntersection hd = -1 :=
  ⟨fun h ↦ (C.selfIntersection_eq_iff hd _).mpr h.normal,
    fun h ↦ ⟨C,(C.selfIntersection_eq_iff hd _).mp h⟩⟩

theorem exceptional_iff_negative :
    IsExceptionalCurveOfFirstKind E i ↔ C.selfIntersection hd < 0 ∧
      (canonicalLine E M).degreeOnCurve C.holomorphic < 0 := by
  rw [C.exceptional_iff hd]
  have h := C.adjunction_degree hd
  omega

end IsEmbeddedRationalCurve

theorem isMinimalSurface_iff_selfIntersection (hd : finrank ℂ E = 2) :
    IsMinimalSurface E M ↔ ∀ (i : RiemannSphere → M) (C : IsEmbeddedRationalCurve E i),
      C.selfIntersection hd ≠ -1 := by
  refine ⟨fun h i C hn ↦ h.no_exceptional i ((C.exceptional_iff hd).mpr hn),
    fun h ↦ ⟨inferInstance,hd,fun i C ↦ ?_⟩⟩
  exact h i C.toIsEmbeddedRationalCurve ((C.toIsEmbeddedRationalCurve.exceptional_iff hd).mp C)

end ComplexGeometry
