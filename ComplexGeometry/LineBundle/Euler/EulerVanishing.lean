module

import ComplexGeometry.LineBundle.Euler.TangentEulerRestriction
import ComplexGeometry.Manifold.Topology.ComplexDuality
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame
public import ComplexGeometry.Topology.Betti.Basic
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass

/-!
# Vanishing of the integral tangent Euler class

In a compact complex manifold with vanishing second Betti number, any
compact hypersurface immersion with continuously trivial normal bundle
has zero tangent Euler class. This applies to each regular fiber over
a curve, whether or not it is connected.
-/

public section

open TauCeti Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F X M : Type} {ι : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)
  {r : ℕ} (hF : finrank ℂ F = r + 1) (hE : finrank ℂ E = r + 2)
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

include hE P hinj hi in
theorem NormalProjection.tangentEuler_eq_zero_of_bettiNumber_eq_zero
    (hL : L.IsContinuouslyTrivial) (hb : bettiNumber M 2 = 0) :
    complexEulerClass F (TangentSpace 𝓘(ℂ,F) : X → Type) hF = 0 := by
  rw [P.tangentEuler_eq_pullback hF hE hi hinj hL]
  exact complex_top_pullback_eq_zero_of_bettiNumber_eq_zero hE hF
    (s := r) (r := r + 1) (by omega) hb _ _

variable {B : Type*} [TopologicalSpace B] [T1Space B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B) (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

theorem regularFiber_tangentEuler_eq_zero_of_bettiNumber_eq_zero
    (hb : bettiNumber M 2 = 0) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    complexEulerClass F (TangentSpace 𝓘(ℂ,F) : ↥(p ⁻¹' {b}) → Type) hF = 0 := by
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage hp.continuous).isCompact
  have hD : finrank ℂ E = r + 2 := by rw [e.finrank_eq, finrank_prod, hF, finrank_self]
  refine (regularFiber_tangentEuler_eq_pullback hF hD e hp b hy).trans ?_
  exact complex_top_pullback_eq_zero_of_bettiNumber_eq_zero hD hF
    (s := r) (r := r + 1) (by omega) hb _ _

end ComplexGeometry
