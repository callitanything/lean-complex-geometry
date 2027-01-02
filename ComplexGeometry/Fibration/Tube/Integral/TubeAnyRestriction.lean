module

import ComplexGeometry.Fibration.Tube.Comparison.TubeRegularRestriction
import ComplexGeometry.Fibration.Tube.Detection.TubeDetectionDense
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.RegularValue.CurveCriticalValues
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Even a singular fiber detects rational constant-sheaf cohomology on a small tube
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (a : U)

variable [ConnectedSpace M] [SecondCountableTopology M] [Nontrivial B]
  (hc : ∀ y, (∀ x, p x = y → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {y}))

include hpr hs e hd hc

/-- This statement concerns sheaf cohomology on the actual fiber.
Local contractibility of the singular fiber is unnecessary. -/
theorem injective_pullConstant_tube_curve :
    Injective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a)) ℚ 1) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let : StronglyLocallyContractibleSpace M := stronglyLocallyContractible_of_real_model E M
  let : ParacompactSpace ↥(Opens.comap (⟨p, hp.continuous⟩ : C(M, B)) U) :=
    DirectImage.paracompact_open _
  apply DirectImage.injective_pullConstant_of_dense
    (⟨p, hp.continuous⟩ : C(M, B)) (injectiveResolution (GX (TopCat.of M) ℚ)) hpr
    (dense_regularValues_curve hp)
  intro c hreg
  exact injective_pullConstant_regular_tube hp hpr hs e b hd c hreg hc

end ComplexGeometry
