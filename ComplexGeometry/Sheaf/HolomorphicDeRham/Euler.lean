module

public import ComplexGeometry.Topology.Betti.Euler
import ComplexGeometry.Sheaf.HolomorphicDeRham.Top
import ComplexGeometry.Sheaf.HolomorphicDeRham.Constants
import ComplexGeometry.Sheaf.Cohomology.Scalar.FourTerms
import ComplexGeometry.Sheaf.Cohomology.Scalar.ConstantBetti
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import ComplexGeometry.Sheaf.Cohomology.Scalar.OfModule
public import ComplexGeometry.Sheaf.HolomorphicDeRham.Cotangent
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import ComplexGeometry.Sheaf.HolomorphicDeRham.Middle

/-!
# The topological Euler characteristic from the holomorphic de Rham sequence
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open CategoryTheory Module TauCeti SheafScalars

open scoped TauCeti.ComplexManifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]
  (d : finrank ℂ E = 2)

variable (X)

include d

/-- The cotangent sheaf has finite cohomology. Compute its alternating
sum without any degeneration assumption on a spectral sequence. -/
theorem cotangent_cohomology :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (ofModule (cotangent E X)).FiniteCohomology ∧
      (ofModule (cotangent E X)).eulerChar =
      moduleEulerChar (.unit (holomorphicStructureSheaf E X)) +
        (canonicalLine E X).holomorphicEulerChar - TauCeti.eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let e := finBasisOfFinrankEq ℂ E d
  have hl := locallyContractible_of_real_model E X
  obtain ⟨h₁,h₂⟩ := four_terms (compatible_inclusion E X) (compatible_d₀ E X)
    (compatible_d₁ X e) (inclusion_d₀ E X) (d₀_d₁ X e)
    (first_exact E X).1 (middle_exact X e) (first_exact E X).2 (epi_d₁ X e)
    (finiteCohomology_constant hl) (finiteCohomology_ofModule _ (isCoherent_structureSheaf E X))
    (finiteCohomology_ofModule _ (canonicalLine E X).isCoherent)
  rw [eulerChar_constant hl,eulerChar_ofModule,eulerChar_ofModule,eulerChar_ofModule] at h₂
  exact ⟨h₁,(eulerChar_ofModule _).trans h₂⟩

theorem finite_cotangent (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (cotangent E X) q) := by
  have := (cotangent_cohomology X d).1.finite q
  exact Module.Finite.equiv (moduleEquiv (cotangent E X) q)

theorem eventually_subsingleton_cotangent :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology (cotangent E X) q) := by
  filter_upwards [(cotangent_cohomology X d).1.bounded] with q hq
  exact (moduleEquiv (cotangent E X) q).symm.injective.subsingleton

/-- Topological Euler characteristic as the alternating sum of the
three holomorphic Euler characteristics on a compact Hausdorff complex surface. The model and
manifold lie in `Type`, matching the current sheaf-cohomology comparison. -/
theorem eulerChar_eq :
    topologicalEulerChar X = structureEulerChar E X - moduleEulerChar (cotangent E X) +
      (canonicalLine E X).holomorphicEulerChar := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [topologicalEulerChar_eq_eulerChar]
  have h := (cotangent_cohomology X d).2
  rw [eulerChar_ofModule, ← moduleEulerChar_eq_of_iso (LineCocycle.trivialModuleIso E X)] at h
  change moduleEulerChar (cotangent E X) = structureEulerChar E X +
    (canonicalLine E X).holomorphicEulerChar - TauCeti.eulerChar X at h
  omega

end ComplexGeometry.HolomorphicDeRham
