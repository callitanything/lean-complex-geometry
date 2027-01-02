module

public import ComplexGeometry.Surface.Resolution.CurveResolution
public import ComplexGeometry.Curve.Normalization.Basic
import ComplexGeometry.Divisor.Reduced.SmoothSupportLength
public import ComplexGeometry.Manifold.Embedding.SliceAtlas
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
import ComplexGeometry.Surface.Blowup.Transform.StrictCycle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# The normalization map from the final smooth curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] {ι : Type u}
  {L : LineCocycle E X ι} {s : L.sections}

namespace CurveResolution

variable (R : CurveResolution s)

/-- The support of the final strict transform with its induced complex structure. -/
def Curve := {y : R.Space | R.strict.val y = 0}

instance curveTopology : TopologicalSpace R.Curve :=
  inferInstanceAs (TopologicalSpace {y : R.Space | R.strict.val y = 0})

instance curveHausdorff : T2Space R.Curve :=
  inferInstanceAs (T2Space {y : R.Space | R.strict.val y = 0})

instance curveCharts : ChartedSpace ℂ R.Curve := R.smooth.embeddedAtlas.chartedSpace

instance curveManifold : IsManifold 𝓘(ℂ) ∞ R.Curve := R.smooth.embeddedAtlas.isManifold

instance curveCompact [CompactSpace X] : CompactSpace R.Curve :=
  isCompact_iff_compactSpace.mp R.smooth.closed.isCompact

def inclusion : R.Curve → R.Space := Subtype.val

theorem holomorphic_inclusion : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ R.inclusion :=
  R.smooth.embeddedAtlas.contMDiff_val

theorem closedEmbedding_inclusion : Topology.IsClosedEmbedding R.inclusion :=
  R.smooth.closed.isClosedEmbedding_subtypeVal

theorem injective_mfderiv_inclusion (b : R.Curve) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) R.inclusion b) :=
  R.smooth.embeddedAtlas.injective_mfderiv_val b

theorem range_inclusion : range R.inclusion = {y | R.strict.val y = 0} :=
  Subtype.range_coe

private theorem strict_zero (b : R.Curve) : R.strict.val (R.inclusion b) = 0 :=
  Subtype.property b

/-- The map to the original surface. -/
def normalization : R.Curve → X := R.projection ∘ R.inclusion

theorem isCurveNormalization : IsCurveNormalization E {x | s.val x = 0} R.normalization := by
  have hs (b : R.Curve) (hb : IsHolomorphicSliceAt ℂ ℂ E {x | s.val x = 0} (R.normalization b)) :
      HasSmoothSupportAt s (R.projection (R.inclusion b)) := fun _ ↦ hb
  refine ⟨R.holomorphic.comp R.holomorphic_inclusion,
    R.proper.comp R.closedEmbedding_inclusion.isProperMap,?_,?_,?_,?_⟩
  · intro x
    have hf := R.sequence.finite_over (finite_singleton x)
    exact (hf.preimage R.closedEmbedding_inclusion.injective.injOn).subset
      fun b hb ↦ ⟨hb,R.strict_zero b⟩
  · rw [normalization,range_comp,range_inclusion,R.sequence.image_zeroSet]
  · intro b hb c hc
    exact R.closedEmbedding_inclusion.injective ((R.outside _ (hs b hb)).2.1 _ hc)
  · intro b hb
    have hi := ((R.outside _ (hs b hb)).1.mfderivToContinuousLinearEquiv (by simp)).injective
    rw [normalization,mfderiv_comp _ ((R.holomorphic _).mdifferentiableAt (by simp))
      ((R.holomorphic_inclusion _).mdifferentiableAt (by simp))]
    exact hi.comp (R.injective_mfderiv_inclusion b)

/-- The integer weight of a branch remembers the original nonreduced divisor. -/
def weight (b : R.Curve) : ℕ := (R.line.multiplicityAt R.strict (R.inclusion b)).toNat

theorem weight_eq (b : R.Curve) :
    (R.weight b : ℕ∞) = R.line.multiplicityAt R.strict (R.inclusion b) :=
  ENat.natCast_toNat (multiplicityAt_ne_top_of_dense R.strict_dense _)

theorem weight_pos (b : R.Curve) : 0 < R.weight b := by
  rw [← Nat.cast_pos (α := ℕ∞),R.weight_eq]
  exact (R.line.multiplicityAt_pos R.strict _).mpr (R.strict_zero b)

theorem isLocallyConstant_weight : IsLocallyConstant R.weight := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,R.dimension])
  exact isLocallyConstant_multiplicityAt e R.smooth (Subset.refl _) R.strict_dense

end CurveResolution

end ComplexGeometry
