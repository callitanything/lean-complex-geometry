module

public import ComplexGeometry.LineBundle.Section.Differential.Normal
public import ComplexGeometry.Divisor.NormalBundle.NormalComparison
public import ComplexGeometry.Divisor.Hypersurface.Cartier

/-!
# Adjunction for the divisor line of a smooth hypersurface

For a parametrized hypersurface the differential of the canonical
section identifies the normal quotient with the restriction of its
divisor line. Adjunction then involves only the ambient line and
canonical bundles.
-/

@[expose] public noncomputable section

open Function Set Module
open scoped ContDiff Manifold

namespace ComplexGeometry

open LineCocycle

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : X → M} (h : IsSmoothHypersurface F E (range i))
  (e : E ≃ₗ[ℂ] F × ℂ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

namespace IsSmoothHypersurface

omit [IsManifold 𝓘(ℂ,F) ∞ X] [TopologicalSpace X] in
theorem canonicalSection_apply (x : X) : (h.canonicalSection e).val (i x) = 0 :=
  (h.canonicalSection_zero_iff e _).mpr (mem_range_self x)

omit [IsManifold 𝓘(ℂ,F) ∞ X] [TopologicalSpace X] in
theorem canonicalSection_surjective (x : X) :
    Surjective (sectionDifferential (h.canonicalSection e) (i x)) :=
  (h.isDefiningSection e).transverse _ (h.canonicalSection_apply e x)

/-- The quotient map to the restriction of the divisor line is differentiation. -/
def normalProjection : NormalProjection E i ((h.line e).pullback hi) :=
  normalProjectionOfSection (h.canonicalSection e) hi (h.canonicalSection_apply e)
    e hinj (h.canonicalSection_surjective e)

/-- The normal bundle is the restriction of the divisor line. -/
def normalIso : (normalLine hi).Iso ((h.line e).pullback hi) :=
  (normalLineProjection e hi hinj).comparisonIso (h.normalProjection e hi hinj)

theorem normalIso_apply (x : X) (v : E) :
    (h.normalIso e hi hinj).hom.val x * (normalLineProjection e hi hinj).project x v =
      sectionDifferential (h.canonicalSection e) (i x) v :=
  (normalLineProjection e hi hinj).comparisonIso_apply (h.normalProjection e hi hinj) x v

include hinj in
theorem normal_picardClass :
    (normalLine hi).picardClass = ((h.line e).pullback hi).picardClass :=
  (h.normalIso e hi hinj).picardClass_eq

/-- Adjunction with the divisor on the ambient space. -/
def adjunction :
    (((canonicalLine E M).tensor (h.line e)).pullback hi).Iso (canonicalLine F X) :=
  adjunctionOfSection (h.canonicalSection e) hi (h.canonicalSection_apply e)
    e hinj (h.canonicalSection_surjective e)

end IsSmoothHypersurface

include e hi hinj in
theorem exists_definingSection_of_closedEmbedding (hemb : Topology.IsClosedEmbedding i) :
    ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s (range i) ∧
      Nonempty ((normalLine hi).Iso (L.pullback hi)) ∧
      Nonempty ((((canonicalLine E M).tensor L).pullback hi).Iso (canonicalLine F X)) := by
  have h := isSmoothHypersurface_of_closedEmbedding e hi hemb hinj
  exact ⟨_,_,h.isDefiningSection e,⟨h.normalIso e hi hinj⟩,⟨h.adjunction e hi hinj⟩⟩

end ComplexGeometry
