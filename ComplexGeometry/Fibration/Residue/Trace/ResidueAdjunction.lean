module

public import ComplexGeometry.Fibration.Adjunction.FibreAdjunction
public import ComplexGeometry.LineBundle.Section.Differential.Normal
public import ComplexGeometry.LineBundle.Morphism.CompositionDifferential

/-!
# Adjunction for the fibre and the horizontal divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : C → M} {b : B} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hc : ∀ x, p (i x) = b)
  (hdi : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))
  (hdp : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i x)))
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

/-- The form on the fibre in the preferred chart at the base point. -/
def fibreOneForm (η : (canonicalLine E M).sections) : (canonicalLine ℂ C).sections :=
  (fibreAdjunction e hi hp hc hdi hdp).sectionsEquivComplex
    ((canonicalLine E M).pullbackSections hi η)

theorem fibreOneForm_apply (η : (canonicalLine E M).sections) (x : C) :
    (fibreOneForm e hp hi hc hdi hdp η).val x = fibreJacobian e i p x * η.val (i x) :=
  rfl

/-- Move the normal to the first position for the residue along the
horizontal divisor. The numerator `v` lives only on that divisor. -/
def residueForm (η : (canonicalLine E M).sections) (v : (L.pullback hj).sections) :
    (canonicalLine ℂ D).sections :=
  -((normalProjectionOfSection s hj hz e hdj hds).adjunction e hj hdj).sectionsEquivComplex
    (((canonicalLine E M).pullback hj).tensorSections (L.pullback hj)
      ((canonicalLine E M).pullbackSections hj η) v)

theorem residueForm_apply (η : (canonicalLine E M).sections) (v : (L.pullback hj).sections)
    (y : D) :
    (residueForm e s hj hz hdj hds η v).val y =
      -(normalDeterminant e (modelDifferential ℂ E j y) (sectionDifferential s (j y)) *
        (η.val (j y) * v.val y)) :=
  rfl

end LineCocycle

end ComplexGeometry
