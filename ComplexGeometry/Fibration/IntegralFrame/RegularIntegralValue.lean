module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralParallel
public import ComplexGeometry.Fibration.LocalProduct.RegularFibreContractible

/-!
# Rational values of integral sections on regular fibres
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B}
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

attribute [local instance] push_leftExact push_additive enough has_ext

/-- The value of a section of the integral direct image at a regular fibre,
expressed in singular cohomology with rational coefficients. -/
def regularIntegralValue (a : U) :
    integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U →+
      RationalCohomology ↥(p ⁻¹' {a.val}) 1 :=
  rationalizedIntegralValue (⟨p, hp.continuous⟩ : C(X, B)) hpr
    (fun b : U ↦ locallyContractible_regularFibre hp b.val (hs b.val)
      (fun x hx ↦ hd x (hx.symm ▸ b.property))) a

theorem regularIntegralValue_restrict {V : Opens B} (i : V ≤ U) (a : V)
    (s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U) :
    regularIntegralValue hp hpr hs (U := V) (fun x hx ↦ hd x (i hx)) a
      (integralFirstRestrict _ i s) =
      regularIntegralValue hp hpr hs hd ⟨a.val, i a.property⟩ s := by
  let : CompactSpace ↥(p ⁻¹' {a.val}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  change RationalCohomology.ofIntegralSheaf _ 1
      (integralFirstValue _ hpr a.val a.property (integralFirstRestrict _ i s)) = _
  rw [integralFirstValue_restrict]
  rfl

end ComplexGeometry
