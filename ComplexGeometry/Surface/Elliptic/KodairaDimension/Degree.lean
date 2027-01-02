module

import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberDenominator
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageDegree
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberCorrection

/-!
# The rational degree of the elliptic canonical bundle formula

The formula uses a surjective holomorphic map from a compact preconnected complex
manifold to a nontrivial compact Hausdorff complex curve. The spaces and chart model
are in `Type` as in the curve genus and multiple-fiber formula.
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (hs : Surjective p)

/-- The rational degree in the canonical bundle formula, computed
entirely from the fibration. -/
@[expose] def ellipticDegree : ℚ :=
  rationalDegree (multipleFiberCorrection hp hs)
    (2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X)

omit [ConnectedSpace B] [T2Space X] in
/-- Expand the degree as `2g(B) - 2 + χ(𝒪_X)` plus a contribution `1 - 1/m` for each
multiple fiber of multiplicity `m`. -/
theorem ellipticDegree_eq_sum :
    ellipticDegree hp hs =
      2 * (curveGenus B : ℚ) - 2 + (structureEulerChar E X : ℚ) +
        ∑ b ∈ (finite_multipleFiberValues hp hs).toFinset,
          (1 - (fiberMultiplicity hp hs b : ℚ)⁻¹) := by
  rw [ellipticDegree,rationalDegree_multipleFiberCorrection]
  push_cast
  rfl

/-- Identify the degree using a first image line without imposing
relative minimality or restrictions on its presentation. -/
theorem ellipticDegree_eq_of_firstImage {κ : Type*} {R : LineCocycle ℂ B κ}
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) (d : finrank ℂ E = 2) :
    ellipticDegree hp hs = rationalDegree (multipleFiberCorrection hp hs)
      (R.homLine (canonicalLine ℂ B)).degree := by
  rw [degree_firstImage_hom_canonicalLine hp hp.continuous.isProperMap hc d ρ]
  rfl

end ComplexGeometry
