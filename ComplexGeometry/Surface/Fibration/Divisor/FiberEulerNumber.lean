module

import ComplexGeometry.Manifold.Topology.ComplexEulerNumber
import ComplexGeometry.LineBundle.Euler.EulerVanishing
public import ComplexGeometry.Divisor.NormalBundle.NormalProjection
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType

/-!
# Euler characteristic of regular fibers over a curve

Only the chosen value needs to be regular. No global fibration,
connectedness or smoothness of the other fibers is required.
-/

@[expose] public noncomputable section

open TauCeti Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F X M : Type} {ι : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ,F) ∞ X]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {i : X → M} {L : LineCocycle F X ι} (P : NormalProjection E i L)
  {r : ℕ} (hF : finrank ℂ F = r + 1) (hE : finrank ℂ E = r + 2)
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

include P hF hE hi hinj in
theorem NormalProjection.eulerChar_eq_zero_of_bettiNumber_eq_zero
    (hL : L.IsContinuouslyTrivial) (hb : bettiNumber M 2 = 0) :
    letI := ComplexManifold.finiteCWType X 𝓘(ℂ,F) (n := ∞) (by simp)
    eulerChar X = 0 := by
  exact eulerChar_eq_zero_of_torsion_tangentEuler hF
    ⟨1, one_ne_zero, by rw [one_smul,
      P.tangentEuler_eq_zero_of_bettiNumber_eq_zero hF hE hi hinj hL hb]⟩

variable {B : Type*} [TopologicalSpace B] [T1Space B]
  [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))

include hp hy in
theorem regularFiber_finiteCWType {D : Type} [NormedAddCommGroup D]
    [NormedSpace ℂ D] [FiniteDimensional ℂ D] (e : E ≃ₗ[ℂ] D × ℂ) :
    FiniteCWType ↥(p ⁻¹' {b}) := by
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage hp.continuous).isCompact
  exact ComplexManifold.finiteCWType ↥(p ⁻¹' {b}) 𝓘(ℂ,D) (n := ∞) (by simp)

/-- Choose a Euclidean model for the level atlas by dimension. -/
def fiberModelEquiv (hd : finrank ℂ E = r + 2) :
    E ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (r + 1)) × ℂ :=
  LinearEquiv.ofFinrankEq _ _ (by simp [hd, finrank_prod])

/-- If a compact complex manifold has complex dimension at least two
and second Betti number zero, every regular fiber of a holomorphic map
to a curve has Euler characteristic zero. -/
theorem regularFiber_eulerChar_eq_zero_of_bettiNumber_eq_zero (hd : finrank ℂ E = r + 2)
    (hb : bettiNumber M 2 = 0) :
    letI := regularFiber_finiteCWType hp b hy (fiberModelEquiv hd)
    eulerChar ↥(p ⁻¹' {b}) = 0 := by
  let D := EuclideanSpace ℂ (Fin (r + 1))
  let e := fiberModelEquiv hd
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp
    (isClosed_singleton.preimage hp.continuous).isCompact
  have hD : finrank ℂ D = r + 1 := by simp [D]
  apply eulerChar_eq_zero_of_torsion_tangentEuler hD
  refine ⟨1, one_ne_zero, ?_⟩
  rw [one_smul]
  exact regularFiber_tangentEuler_eq_zero_of_bettiNumber_eq_zero hD e hp b hy hb

end ComplexGeometry
