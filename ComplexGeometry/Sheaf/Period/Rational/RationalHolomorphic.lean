module

public import ComplexGeometry.Sheaf.Comparison.Real.SingularHolomorphic
public import ComplexGeometry.Topology.Cohomology.Integral.RationalPeriods
public import Mathlib.Algebra.Module.LinearMap.Rat

/-!
# Rational cohomology classes with holomorphic values

The cohomology of a holomorphic module carries its rational scalar
action through the complex numbers. The comparison on rational
chains is linear for that action.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E F : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {f : M → N}

instance moduleCohomologyRatModule (A : SheafOfModules.{0} (holomorphicStructureSheaf E M))
    (n : ℕ) : Module ℚ (moduleCohomology A n) :=
  Module.compHom _ (algebraMap ℚ ℂ)

theorem moduleCohomology_rat_smul {A : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    {n : ℕ} (q : ℚ) (x : moduleCohomology A n) :
    q • x = (q : ℂ) • x := by
  rfl

variable [T2Space M] [ParacompactSpace M]

variable (E M) in
/-- Pull rational classes back to integral chains and include the
coefficients as locally constant holomorphic functions. -/
def rationalToHolomorphic (n : ℕ) :
    RationalCohomology M n →ₗ[ℚ] holomorphicCohomology E M n :=
  ((singularToHolomorphic E M (Rat.castHom ℂ).toAddMonoidHom n).comp
    (rationalCohomologyEquiv M n).toAddEquiv.toAddMonoidHom).toRatLinearMap

variable {n : ℕ}

variable (E) in
theorem rationalToHolomorphic_integral (a : SingularCohomology M ℤ n) :
    rationalToHolomorphic E M n (Singular.withRationalCoefficients M n a) =
      singularToHolomorphic E M (Int.castRingHom ℂ).toAddMonoidHom n a := by
  change singularToHolomorphic E M (Rat.castHom ℂ).toAddMonoidHom n
    ((rationalCohomologyEquiv M n) ((rationalCohomologyEquiv M n).symm (rationalize M n a))) = _
  rw [LinearEquiv.apply_symm_apply]
  change singularToHolomorphic E M (Rat.castHom ℂ).toAddMonoidHom n
    (ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap (simplices M) (fromInteger ℚ 1) n a) = _
  rw [singularToHolomorphic_coeff]
  have hc : (Rat.castHom ℂ).toAddMonoidHom.comp (fromInteger ℚ 1).toAddMonoidHom =
      (Int.castRingHom ℂ).toAddMonoidHom := by
    ext
    simp [fromInteger]
  rw [hc]

theorem rationalToHolomorphic_pullback [T2Space N] [ParacompactSpace N]
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (a : RationalCohomology N n) :
    rationalToHolomorphic E M n (TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) n a) =
      holomorphicCohomologyPullback hf n (rationalToHolomorphic F N n a) := by
  change singularToHolomorphic E M (Rat.castHom ℂ).toAddMonoidHom n
    (rationalCohomologyEquiv M n (TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) n a)) = _
  rw [rationalCohomologyEquiv_pullback, singularToHolomorphic_pullback (F := F) hf]
  rfl

end ComplexGeometry
