module

import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveIntegralLift
import ComplexGeometry.Fibration.IntegralFrame.IntegralRegularFiber
import ComplexGeometry.Fibration.Parallel.RegularRationalSections
public import ComplexGeometry.Fibration.IntegralFrame.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Primitive division on a connected open set of regular values
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E D F : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  (e : E ≃ₗ[ℂ] F × D) {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p)
  (hs : Surjective p) [SecondCountableTopology X]
  {U : Opens B} [SecondCountableTopology ↥U] [PreconnectedSpace ↥U]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

include e hs hd

/-- It is enough to know the first Betti number on one fiber. -/
theorem exists_primitive_integral_section_of_regular (a : U)
    (ha : bettiNumber ↥(p ⁻¹' {a.val}) 1 = 2)
    {z : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U} (hz : z ≠ 0) :
    ∃ (n : ℕ) (_ : 0 < n) (s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U),
      n • s = z ∧ IsPrimitiveIntegralSection (⟨p, hp.continuous⟩ : C(X, B)) hpr s := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : StronglyLocallyContractibleSpace X := stronglyLocallyContractible_of_real_model E X
  have hprod := hasProductBasis_regularValues hp hpr hs hd
  have hreg : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x) := by
    intro x hx
    exact hd x (hx ▸ a.property)
  have he := nonempty_integralFirstEquiv_of_regular e hp hpr a.val hreg ha
  exact exists_primitive_integral_section_of_fiber ⟨p, hp.continuous⟩ hpr hprod a he hz

end ComplexGeometry
