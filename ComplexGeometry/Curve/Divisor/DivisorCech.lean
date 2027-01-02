module

public import ComplexGeometry.LineBundle.Cohomology.LineCech
public import ComplexGeometry.Curve.Divisor.Section.DivisorSheafEquiv
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.RiemannRoch
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf

/-!
# Cohomology of a line represented by a divisor

The comparison is linear for the same field of scalars in all degrees.
Specializing it to the trivial line identifies the two analytic genera.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open CategoryTheory Opposite
open TauCeti.AlgebraicGeometry (WeilDivisor)
open TauCeti.RiemannSurface

open TauCeti.Topology LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] (D : Function.locallyFinsupp B ℤ)

def divisorCechEquiv (n : ℕ) :
    divisorCechCohomology (toWeil D) n ≃ₗ[ℂ] (line D).cohomology n := by
  exact ((cechCohomology (TopCat.of B) (ModuleCat.{0} ℂ) n).mapIso
    ((TopCat.Sheaf.forget (ModuleCat.{0} ℂ) (TopCat.of B)).mapIso
      (divisorSheafIso D).symm)).toLinearEquiv.trans ((line D).cechCohomologyEquiv n)

def divisorCechEquivOfIso {ι : Type*} {L : LineCocycle ℂ B ι}
    (e : (line D).Iso L) (n : ℕ) :
    divisorCechCohomology (toWeil D) n ≃ₗ[ℂ] L.cohomology n := by
  exact (divisorCechEquiv D n).trans (moduleCohomologyEquiv n e.moduleIso)

theorem analyticGenus_eq_curveGenus : analyticGenus B = curveGenus B := by
  have hz : (line (0 : Function.locallyFinsupp B ℤ)).picardClass =
      (trivial ℂ B).picardClass := by
    rw [picardClass_trivial]
    exact (toPicard B).map_one
  obtain ⟨e⟩ := (picardClass_eq_iff _ _).mp hz
  have he := (divisorCechEquivOfIso (0 : Function.locallyFinsupp B ℤ) e 1).finrank_eq
  have he' : Module.finrank ℂ (divisorCechCohomology (0 : WeilDivisor B) 1) =
      Module.finrank ℂ ((trivial ℂ B).cohomology 1) := by
    rw [(toWeil (B := B)).map_zero] at he
    exact he
  simpa only [curveGenus] using (analyticGenus_eq_finrank_divisorCechCohomology (X := B)).trans he'

end ComplexGeometry.CurveDivisor
