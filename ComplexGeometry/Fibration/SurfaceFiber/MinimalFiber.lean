module

import ComplexGeometry.Surface.MinimalModel.MinimalSurface
import ComplexGeometry.Fibration.Canonical.Restriction.RegularChern
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Surface.Exceptional.Basic

/-!
# Minimality of the smooth surface fibers of a holomorphic map
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M : Type} {B : Type*}
  [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [T1Space B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) (b : B)
  (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

theorem regularFiber_isMinimal_of_rationalFirstChern_eq_zero (hF : finrank ℂ F = 2)
    (hc : (canonicalLine E M).rationalFirstChern = 0) :
    letI := (regularFiberAtlas e hp b hy).chartedSpace
    letI := (regularFiberAtlas e hp b hy).isManifold
    IsMinimalSurface F ↥(p ⁻¹' {b}) := by
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let := paracompactSpace_fiber hp.continuous b
  exact isMinimalSurface_of_rationalFirstChern_eq_zero hF
    (regularFiber_rationalFirstChern_eq_zero e hp b hy hc)

theorem regularFiber_isMinimal_of_bettiNumber_eq_zero (hF : finrank ℂ F = 2)
    (hb : bettiNumber M 2 = 0) :
    letI := (regularFiberAtlas e hp b hy).chartedSpace
    letI := (regularFiberAtlas e hp b hy).isManifold
    IsMinimalSurface F ↥(p ⁻¹' {b}) :=
  regularFiber_isMinimal_of_rationalFirstChern_eq_zero e hp b hy hF
    ((canonicalLine E M).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb)

end ComplexGeometry
