module

public import ComplexGeometry.Surface.Divisor.Component.ReducedMultiplicityOne
public import ComplexGeometry.Fibration.RegularFiber.RegularFiberDivisor
public import ComplexGeometry.Surface.Fibration.Divisor.VerticalCanonicalFactor

/-!
# Geometric multiplicity and primitive fiber lines of a fibration over a curve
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

/-- The geometric multiplicity of a fiber is the gcd of the weights of
its irreducible components. -/
def fiberMultiplicity (b : B) : ℕ :=
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  D.multiplicity

/-- The line of the fiber with the common factor of the weights removed. -/
abbrev primitiveFiberLine (b : B) :
    LineCocycle E X (↥(divisorComponents (fiberDivisorSection hp b)) → X) :=
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  D.primitiveLine

/-- Canonical section of the primitive fiber. -/
abbrev primitiveFiberSection (b : B) : (primitiveFiberLine hp hs b).sections :=
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  D.primitiveSection

theorem fiberMultiplicity_eq (b : B)
    (D : IsCompactDivisor (fiberDivisorSection hp b))
    [h : Fintype ↥(divisorComponents (fiberDivisorSection hp b))] :
    fiberMultiplicity hp hs b = D.multiplicity := by
  have he : D.finite.fintype = h := Subsingleton.elim _ _
  subst h
  rfl

theorem fiberMultiplicity_pos (b : B) : 0 < fiberMultiplicity hp hs b := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  obtain ⟨x,hx⟩ := hs b
  exact D.multiplicity_pos ⟨x,(fiberDivisorSection_zero_iff hp b x).mpr hx⟩

theorem fiberMultiplicity_regular {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    fiberMultiplicity hp hs b = 1 := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact D.multiplicity_of_reduced ((isDefiningSection_fiberDivisorSection hp b hd).isReduced e)
    (show (p ⁻¹' {b}).Nonempty from hs b)

theorem primitiveFiberSection_zero_iff (b : B) (x : X) :
    (primitiveFiberSection hp hs b).val x = 0 ↔ p x = b := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact (D.primitive_zero_iff x).trans (fiberDivisorSection_zero_iff hp b x)

theorem compact_primitiveFiberSection (b : B) :
    IsCompactDivisor (primitiveFiberSection hp hs b) := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact D.primitiveDivisor

theorem primitiveFiberLine_power (b : B) :
    ∃ e : ((CurveDivisor.line (CurveDivisor.point b)).pullback hp).Iso
      ((primitiveFiberLine hp hs b).power (fiberMultiplicity hp hs b)),
      e.sectionsEquiv (fiberDivisorSection hp b) =
        (primitiveFiberLine hp hs b).powSection (primitiveFiberSection hp hs b)
          (fiberMultiplicity hp hs b) := by
  let D := of_surjective_fiber hp b hs
  let := D.finite.fintype
  exact D.exists_iso_primitive_pow

end ComplexGeometry
