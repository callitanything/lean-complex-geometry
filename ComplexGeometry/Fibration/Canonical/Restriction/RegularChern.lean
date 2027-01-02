module

public import ComplexGeometry.LineBundle.Chern.RationalChern
public import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.LineBundle.Chern.Operations

/-!
# The rational first Chern class of the canonical bundle of a regular fiber

Only the chosen value needs to be regular. Neither the smooth fibers
nor the entire map need to be proper.
-/

public section

open Function Set ANNS.AlgebraicTopology
open scoped Manifold ContDiff

namespace ComplexGeometry

theorem paracompactSpace_fiber {X Y : Type*} [TopologicalSpace X] [ParacompactSpace X]
    [TopologicalSpace Y] [T1Space Y] {f : X → Y} (hf : Continuous f) (y : Y) :
    ParacompactSpace ↥(f ⁻¹' {y}) :=
  (isClosed_singleton.preimage hf).isClosedEmbedding_subtypeVal.paracompactSpace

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

theorem regularFiber_firstChern :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fiber hp.continuous b
    (canonicalLine F ↥(p ⁻¹' {b})).firstChern =
      singularPullback ℤ (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥(p ⁻¹' {b}),M))
        2 (canonicalLine E M).firstChern := by
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let := paracompactSpace_fiber hp.continuous b
  exact (regularFiberAdjunction e hp b hy).firstChern_eq.symm.trans
    ((canonicalLine E M).firstChern_pullback A.contMDiff_val)

theorem regularFiber_rationalFirstChern_eq_zero
    (hc : (canonicalLine E M).rationalFirstChern = 0) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fiber hp.continuous b
    (canonicalLine F ↥(p ⁻¹' {b})).rationalFirstChern = 0 := by
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let := paracompactSpace_fiber hp.continuous b
  exact (regularFiberAdjunction e hp b hy).rationalFirstChern_eq.symm.trans
    ((canonicalLine E M).rationalFirstChern_pullback_eq_zero A.contMDiff_val hc)

theorem regularFiber_rationalFirstChern_of_bettiNumber_eq_zero (hb : bettiNumber M 2 = 0) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fiber hp.continuous b
    (canonicalLine F ↥(p ⁻¹' {b})).rationalFirstChern = 0 :=
  regularFiber_rationalFirstChern_eq_zero e hp b hy
    ((canonicalLine E M).rationalFirstChern_eq_zero_of_bettiNumber_eq_zero hb)

end ComplexGeometry
