module

public import ComplexGeometry.Surface.Residue.Horizontal.HorizontalPrincipalParts
import ComplexGeometry.Fibration.Residue.Pairing.FirstImageResidueOrder
import ComplexGeometry.Fibration.Residue.PrincipalParts.Value
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Trace
import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential

/-!
# The trace and its order criterion for the chosen horizontal curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Opposite TauCeti.RiemannSurface
open CategoryTheory LineCocycle LineCocycle.IsDefiningSection

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {D : Set X} (hD : IsSmoothHorizontalCurve E p D)
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ)

namespace IsSmoothHorizontalCurve

variable [T2Space X] [IsManifold 𝓘(ℂ) ∞ B] (hpr : IsProperMap p)
  (η : (canonicalLine E X).sections)

/-- Direct image of principal parts on the curve in its embedded atlas. -/
abbrev parts : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B) := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let j := hD.smooth.embeddedAtlas.contMDiff_val
  exact (holomorphicPushforward hp).obj ((holomorphicPushforward j).obj
    ((hD.smooth.line).pullback j).moduleSheaf)

include e in
/-- Residue followed by the trace of differentials to the base curve. -/
def trace : hD.parts hp ⟶ (canonicalLine ℂ B).moduleSheaf := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  exact principalPartsTrace hD.smooth.embeddedAtlas.contMDiff_val hD.defining e
    hD.smooth.closed.isClosedEmbedding_subtypeVal hD.smooth.embeddedAtlas.injective_mfderiv_val hp
    hpr hD.finite_preimage η

theorem trace_congr (b : B) {u v : moduleStalk (hD.parts hp) b}
    (h : moduleStalkMap b (hD.boundary hp) u = moduleStalkMap b (hD.boundary hp) v) :
    moduleStalkMap b (hD.trace hp e hpr η) u = moduleStalkMap b (hD.trace hp e hpr η) v := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  exact principalPartsTrace_congr hD.smooth.embeddedAtlas.contMDiff_val hD.defining e
    hD.smooth.closed.isClosedEmbedding_subtypeVal hD.smooth.embeddedAtlas.injective_mfderiv_val hp
    hpr hD.finite_preimage η b h

theorem exists_trace_ne_zero_iff (b : B) :
    (∃ (U : Opens B) (hb : b ∈ U) (v : (hD.parts hp).val.obj (op U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (hD.trace hp e hpr η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) ↔
      letI := hD.smooth.embeddedAtlas.chartedSpace
      let j := hD.smooth.embeddedAtlas.contMDiff_val
      ∃ y : D, p y.val = b ∧
        ((canonicalLine E X).pullback j).vanishingOrder ((canonicalLine E X).pullbackSections j η) y <
          localMultiplicity (p ∘ (Subtype.val : D → X)) y := by
  let := hD.smooth.embeddedAtlas.chartedSpace
  let := hD.smooth.embeddedAtlas.isManifold
  exact exists_principalPartsTrace_ne_zero_iff hD.smooth.embeddedAtlas.contMDiff_val
    hD.defining e hD.smooth.closed.isClosedEmbedding_subtypeVal
    hD.smooth.embeddedAtlas.injective_mfderiv_val hp hpr hD.finite_preimage η b

end IsSmoothHorizontalCurve

end ComplexGeometry
