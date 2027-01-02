module

import ComplexGeometry.Surface.Fibration.Period.SmoothProjection
import ComplexGeometry.Surface.OneForm.Primitive.Irregularity
import ComplexGeometry.Surface.Cover.InvariantIrregularity
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMotion
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Manifold.Covering.Lift.LiftAtlas
import ComplexGeometry.Surface.Fibration.Period.ChangeOfBase
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Excluding periodic first cohomology on a surface of nonpositive Euler number
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

open scoped Manifold ContDiff ENat TauCeti.ComplexManifold
open Module TauCeti TopologicalSpace RationalCohomology

namespace FiberSquare

variable {E X B C F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [T2Space C] [ConnectedSpace C] [Nontrivial C]
  [TopologicalSpace F] [ConnectedSpace F] {p : X → B} {q : C → B}
  {u : ℂ → B} {v : ℂ → C} {g : ℂ → ℂ}

/-- Trivial return action after an unramified base change supplies an invariant
class on a connected unramified cover of the surface. -/
theorem positive_after_base_change (h : IsSurfaceOfGeneralType E X)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
    (hc : ∀ b, IsPreconnected (p ⁻¹' {b}))
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hC : 0 < curveGenus C)
    (T : FiberMotion p u F) (hv : IsCoveringMap v) (hvs : Surjective v)
    (hg : Continuous g) (hg₀ : g 0 = 0) (he : ∀ z, q (v z) = u (g z))
    (hr : ∀ z, v z = v 0 → ∀ r : u (g z) = u 0, pullback (T.atReturn (g z) r) 1 =
      pullback (T.atReturn 0 rfl) 1)
    (hn : Nontrivial (RationalCohomology ↥(p ⁻¹' {u 0}) 1)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := (motion T hv.continuous hg he).connectedSpace hvs
  let := compactSpace hp.continuous hq.contMDiff.continuous
  have ht := (isCoveringMap_total hp.continuous
    (isLocalHomeomorph_iff_isCoveringMap.mp hq.isLocalHomeomorph)).isLocalHomeomorph
  let := liftAtlas E ht
  let := isManifold_liftAtlas (𝕜 := ℂ) (F := E) ht
  have ht' := isLocalDiffeomorph_liftAtlas (𝕜 := ℂ) (F := E) ht
  obtain ⟨hb,hd'⟩ := base_submersion hp hd hq ht'
  let : CompactSpace ↥(base p q ⁻¹' {v 0}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (base p q).continuous).isCompact
  let e := fiberAt p ((he 0).trans (congrArg u hg₀))
  obtain ⟨β,hβ⟩ := exists_ne (0 : RationalCohomology ↥(p ⁻¹' {u 0}) 1)
  let α := homeomorphPullback e 1 β
  have hα : α ≠ 0 := (map_ne_zero_iff _ (homeomorphPullback e 1).injective).mpr hβ
  have hi := invariant_after_base_change T hv hg hg₀ he hr α
  apply lt_of_not_ge
  intro hx
  obtain ⟨M,hM,hr',hneg⟩ := h.model_of_cover_invariant hb (surjective_base hs q)
    (preconnected_base hc q) hd' hC ht' ⟨v 0,trivial⟩ α hi hα hx
  exact hneg.not_gt (SurfaceIndex.positive_of_irregularity M.minimal hM hr')

end FiberSquare

end ComplexGeometry
