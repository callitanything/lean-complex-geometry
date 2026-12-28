module

public import ComplexGeometry.Surface.Elliptic.Adjunction.AdjointEuler
public import ComplexGeometry.Surface.Elliptic.Adjunction.AdjointOrder
public import ComplexGeometry.Surface.Elliptic.Multiple.ReducedMultipleFibre

/-!
# Determination of the vertical coefficient on smooth primitive fibres
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

open CurveDivisor
namespace LineCocycle.IsCompactDivisor

variable (D : IsCompactDivisor (fibreDivisorSection hp b))
  [Fintype ↥(divisorComponents (fibreDivisorSection hp b))] (d : finrank ℂ E = 2)
  {κ : Type*} (A : LineCocycle ℂ B κ)
  {n : ℕ} {f : (D.primitiveLine.power n).Hom ((A.pullback hp).homLine (canonicalLine E X))}
  (hf : ∀ x, p x = b → f.val x ≠ 0)
  (hg : arithmeticGenus D.primitiveSection = 1)

include hpr hc d hf hg

theorem coefficient_of_defining (hn : n < D.multiplicity)
    (hs : IsDefiningSection D.primitiveSection (p ⁻¹' {b})) :
    n + 1 = D.multiplicity := by
  apply D.coefficient_of_adjoint hp b hpr hc d A hf hn
  have he := D.primitiveDivisor.finrank_adjoint_of_defining d hs (hc b)
    (D.fibre_primitive_numericallyConnected hp b d (hc b))
  rw [hg] at he
  omega

theorem adjoint_subsingleton_of_small_coefficient (hn : n+1 < D.multiplicity) :
    Subsingleton (moduleCohomology (divisorModule D.primitiveSection
      ((canonicalLine E X).tensor D.primitiveLine)) 1) := by
  apply D.primitiveDivisor.subsingleton_cohomology_one d _ hg
  · have hs : ∀ x, D.primitiveSection.val x = 0 → p x = b :=
      fun x hx ↦ (fibreDivisorSection_zero_iff hp b x).mp ((D.primitive_zero_iff x).mp hx)
    rw [degree_tensor,D.degree_of_factor_on_fibre hp b hc d A hf _ hs,
      D.fibre_primitive_square_zero hp b d (hc b).nonempty,add_zero]
  · by_contra h
    exact hn.ne (D.coefficient_of_adjoint hp b hpr hc d A hf (by omega) h)

end LineCocycle.IsCompactDivisor

end ComplexGeometry
