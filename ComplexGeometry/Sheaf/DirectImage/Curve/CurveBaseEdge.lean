module

import ComplexGeometry.Sheaf.DirectImage.Curve.CurveFirstImage
import ComplexGeometry.Sheaf.DirectImage.Curve.CurveUnitImage
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Curve.RiemannRoch.Basic
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.DirectImage.Edge.FirstEdgeKernel

/-!
# The base contribution to irregularity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace B] [Nontrivial B] [PreconnectedSpace X]
  (hpr : IsProperMap p) (hs : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

open Module LineCocycle

/-- Transport the kernel description through a given isomorphism
of the unit with its direct image. -/
def holomorphicFirstEdgeKerOfIso
    (e : SheafOfModules.unit (holomorphicStructureSheaf ℂ B) ≅ holomorphicDirectImage hp) :
    holomorphicCohomology ℂ B 1 ≃ₗ[ℂ] LinearMap.ker (holomorphicFirstEdge hp) :=
  (moduleCohomologyEquiv 1 e).trans (moduleBaseEdgeEquiv hp)

include hpr hs hc

omit [T2Space X] [CompactSpace B] in
theorem finrank_ker_holomorphicFirstEdge :
    finrank ℂ (LinearMap.ker (holomorphicFirstEdge hp)) = curveGenus B := by
  obtain ⟨e⟩ := nonempty_curveDirectImageIso hp hpr hs hc
  exact ((moduleCohomologyEquiv 1 (trivialModuleIso ℂ B)).trans
    (holomorphicFirstEdgeKerOfIso hp e)).finrank_eq.symm

theorem finrank_holomorphicCohomology_one_of_curve_map :
    finrank ℂ (holomorphicCohomology E X 1) =
      curveGenus B + finrank ℂ (moduleCohomology (holomorphicFirstDirectImage hp) 0) := by
  obtain ⟨e⟩ := nonempty_curveDirectImageIso hp hpr hs hc
  exact ((isCoherent_structureSheaf E X).finrank_first_curve hp hpr).trans
    (congrArg (· + _) (moduleCohomologyEquiv 1 (trivialModuleIso ℂ B ≪≫ e)).finrank_eq.symm)

theorem finrank_holomorphicCohomology_one_of_line {ι : Type*} {R : LineCocycle ℂ B ι}
    (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    finrank ℂ (holomorphicCohomology E X 1) = curveGenus B + finrank ℂ R.sections :=
  (finrank_holomorphicCohomology_one_of_curve_map hp hpr hs hc).trans
    (congrArg (_ + ·) ((moduleCohomologyEquiv 0 φ.symm).trans R.cohomologyZero).finrank_eq)

end ComplexGeometry
