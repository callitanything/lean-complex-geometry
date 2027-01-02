module

import ComplexGeometry.Fibration.Parallel.RegularRationalSections
import ComplexGeometry.Fibration.Parallel.ParallelPunctures
public import ComplexGeometry.Sheaf.Period.Rational.RationalSections
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# Extending rational sections across extra punctures of a curve
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {X B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [SecondCountableTopology X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [PreconnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  {U V : Opens B} [SecondCountableTopology U] [SecondCountableTopology V]
  (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hu : IsDiscrete (U : Set B)ᶜ) (hv : IsDiscrete (V : Set B)ᶜ)
  (hle : V ≤ U)

include hp hpr hs hd hu hv hle

/-- Restriction on sections of the first higher direct image is bijective
when the additional punctures are regular values. -/
theorem bijective_rationalFirstRestrict_of_discrete_compl (hn : (V : Set B).Nonempty) :
    Bijective (rationalFirstRestrict (⟨p, hp.continuous⟩ : C(X, B)) hle) := by
  let := FiniteDimensional.proper ℂ E
  let := ChartedSpace.locallyCompactSpace E X
  let := stronglyLocallyContractible_of_real_model E X
  exact bijective_rationalFirstRestrict _ (hasProductBasis_regularValues hp hpr hs hd) hle
    (bijective_restrictParallel_of_discrete_compl hp hpr hs hd hu hv hle hn 1)

end ComplexGeometry
