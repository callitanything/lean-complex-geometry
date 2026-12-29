module

public import ComplexGeometry.Surface.Metric.SelfDual.ClosedForm
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti
public import ComplexGeometry.Topology.Cohomology.Rational.RationalBetti
public import ComplexGeometry.Surface.Intersection.Pairing.SurfacePairing

/-!
# The rank comparison with de Rham cohomology
-/

@[expose] public noncomputable section

open ComplexGeometry TauCeti Module AlgebraicTopology CategoryTheory TensorProduct
open scoped Manifold ContDiff TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Betti
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [CompactSpace M]
local notation "J" => 𝓘(ℝ,E)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable (M) in
def realHomologyEquiv (n : ℕ) : (ℝ ⊗[ℤ] IntegralHomology M n) ≃ₗ[ℝ] ((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
    (ModuleCat.of ℝ ℝ)).obj (TopCat.of M) := by
  let e : IntegralHomology M n ≃ₗ[ℤ] ((TauCeti.singularChains ℤ).obj (TopCat.of M)).homology n :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app (TopCat.of M)).toLinearEquiv
  letI : Module.Flat ℤ ℝ := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  exact (e.baseChange ℤ ℝ).trans (TauCeti.singularHomologyTensorIso ℤ ℝ (TopCat.of M) n).toLinearEquiv

open ComplexGeometry.SurfaceAnalysis.Pointwise

theorem deRham_rank (h : finrank ℂ E = 2) :
    finrank ℝ (deRhamCohomology J M 2) = finrank ℤ (IntegralHomology M 2) := by
  have he : finrank ℝ E = 3+1 := real_dimension_of_complex (r := 1) h
  have hb := (surfaceOrientation E M h).finrank_deRhamCohomology_eq_finrank_singularHomology
    he (show 2+2 = 3+1 from rfl)
  rw [hb, ← (realHomologyEquiv M 2).finrank_eq]
  exact congrArg Cardinal.toNat (TensorProduct.isBaseChange ℤ (IntegralHomology M 2) ℝ).rank_eq

end ComplexGeometry.SurfaceAnalysis.Betti
