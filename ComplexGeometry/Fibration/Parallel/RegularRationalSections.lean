module

public import ComplexGeometry.Sheaf.Period.Rational.RationalSections
public import ComplexGeometry.Fibration.LocalProduct.RegularProducts
public import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Rational higher direct images over regular values of a proper holomorphic map
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E D : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  {U V : Opens B}

theorem hasProductBasis_regularValues (hpr : IsProperMap p) (hs : Surjective p)
    [SecondCountableTopology U]
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    HasProductBasis (⟨p, hp.continuous⟩ : C(X, B)) U := by
  apply HasLocalProducts.hasProductBasis D (hasLocalProducts_tube hp hpr hs hd)
  intro b
  exact isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)

variable [SecondCountableTopology X]

/-- The family on the actual level sets associated to a section of the first
higher direct image. -/
def rationalValues (U : Opens B) :
    rationalFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U →+
      parallelFiberClasses (⟨p, hp.continuous⟩ : C(X, B)) U 1 :=
  letI := FiniteDimensional.proper ℂ E
  letI := ChartedSpace.locallyCompactSpace E X
  letI := stronglyLocallyContractible_of_real_model E X
  rationalFirstValues (⟨p, hp.continuous⟩ : C(X, B)) U

theorem bijective_rationalValues (hpr : IsProperMap p) (hs : Surjective p)
    [SecondCountableTopology U]
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    Bijective (rationalValues hp U) := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.locallyCompactSpace E X
  let := stronglyLocallyContractible_of_real_model E X
  exact bijective_rationalFirstValues _ (hasProductBasis_regularValues hp hpr hs hd)

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, E) ∞ X]
  [IsManifold 𝓘(ℂ, D) ∞ B] [T2Space B] in
theorem rationalValues_restrict (e : V ≤ U)
    (s : rationalFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U) :
    rationalValues hp V (rationalFirstRestrict _ e s) =
      restrictParallel _ e 1 (rationalValues hp U s) := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.locallyCompactSpace E X
  let := stronglyLocallyContractible_of_real_model E X
  exact rationalFirstValues_restrict _ e s

end ComplexGeometry
