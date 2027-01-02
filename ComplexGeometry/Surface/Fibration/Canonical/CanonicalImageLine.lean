module

import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine
import ComplexGeometry.Fibration.DirectImage.TrivialRegularFiber
import ComplexGeometry.Fibration.DirectImage.RankOne.GenericDirectLine
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Surface.Fibration.Divisor.FiberGenus

/-!
# The canonical image line of a genus one fibration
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
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))

open Module LineCocycle HolomorphicModule

include hpr hc in
/-- The direct image of the canonical line is a line as soon as
one nonempty connected regular fiber has genus one. -/
theorem exists_canonicalImageLine_of_genus_one
    (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ A : LineCocycle ℂ B B, Nonempty (A.moduleSheaf ≅
      (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) := by
  apply exists_directImageLine_of_regular_rank_one hp hpr
  intro b hb
  have hk : IsCompact (p ⁻¹' {b}) := hpr.isCompact_preimage isCompact_singleton
  have ha := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  have hbg : (regularFiberAtlas e hp b hb).genus = 1 :=
    (finrank_divisorStructure_regular hp b e hb).symm.trans
      ((finrank_divisorStructure_of_one_regularFiber hp hpr e c hd hc b).trans hg)
  have ho := ((regularFiberAtlas e hp b hb).order_eq_one_iff hk ha).mpr hbg
  exact ((isTrivialOnRegularFiber_canonical_iff e hp b hb).mpr ho).dimension_eq_one e hp hk ha

end ComplexGeometry
