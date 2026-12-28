module

public import ComplexGeometry.Surface.Divisor.Component.ReducedMultiplicityOne
public import ComplexGeometry.Fibration.RegularFibre.RegularFibreDivisor
public import ComplexGeometry.Surface.Fibration.Divisor.VerticalCanonicalFactor

/-!
# Geometric multiplicity and primitive fibre lines of a fibration over a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)

open LineCocycle.IsCompactDivisor

/-- The geometric multiplicity of a fibre is the gcd of the weights of
its irreducible components. -/
def fibreMultiplicity (b : B) : ℕ :=
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  D.multiplicity

/-- The line of the fibre with the common factor of the weights removed. -/
abbrev primitiveFibreLine (b : B) :
    LineCocycle E X (↥(divisorComponents (fibreDivisorSection hp b)) → X) :=
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  D.primitiveLine

/-- Canonical section of the primitive fibre. -/
abbrev primitiveFibreSection (b : B) : (primitiveFibreLine hp hs b).sections :=
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  D.primitiveSection

theorem fibreMultiplicity_eq (b : B)
    (D : IsCompactDivisor (fibreDivisorSection hp b))
    [h : Fintype ↥(divisorComponents (fibreDivisorSection hp b))] :
    fibreMultiplicity hp hs b = D.multiplicity := by
  have he : D.finite.fintype = h := Subsingleton.elim _ _
  subst h
  rfl

theorem fibreMultiplicity_pos (b : B) : 0 < fibreMultiplicity hp hs b := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  obtain ⟨x,hx⟩ := hs b
  exact D.multiplicity_pos ⟨x,(fibreDivisorSection_zero_iff hp b x).mpr hx⟩

theorem fibreMultiplicity_regular {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    fibreMultiplicity hp hs b = 1 := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact D.multiplicity_of_reduced ((isDefiningSection_fibreDivisorSection hp b hd).isReduced e)
    (show (p ⁻¹' {b}).Nonempty from hs b)

theorem primitiveFibreSection_zero_iff (b : B) (x : X) :
    (primitiveFibreSection hp hs b).val x = 0 ↔ p x = b := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact (D.primitive_zero_iff x).trans (fibreDivisorSection_zero_iff hp b x)

theorem compact_primitiveFibreSection (b : B) :
    IsCompactDivisor (primitiveFibreSection hp hs b) := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact D.primitiveDivisor

theorem primitiveFibreLine_power (b : B) :
    ∃ e : ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).Iso
      ((primitiveFibreLine hp hs b).power (fibreMultiplicity hp hs b)),
      e.sectionsEquiv (fibreDivisorSection hp b) =
        (primitiveFibreLine hp hs b).powSection (primitiveFibreSection hp hs b)
          (fibreMultiplicity hp hs b) := by
  let D := of_surjective_fibre hp b hs
  let := D.finite.fintype
  exact D.exists_iso_primitive_pow

end ComplexGeometry
