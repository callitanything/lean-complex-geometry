module

import ComplexGeometry.LineBundle.Chern.IntegralCoboundary
public import ANNS.ChapterII.ContinuousAtlasEdges
public import ComplexGeometry.LineBundle.Continuous.ContinuousCocycle
public import ComplexGeometry.LineBundle.Exponential.AnalyticLogCochain
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ContinuousHolomorphic

/-!
# The holomorphic line of a logarithmic primitive
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry.HolomorphicCech

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {U : M → Opens M}
  (hU : ∀ x, x ∈ U x)
  (f : A (holomorphicAdditiveSheaf E M) U 1)
  {z : A (GX (TopCat.of M) ℤ) U 2}
  (hf : d (holomorphicAdditiveSheaf E M) U 1 f =
    cm U (constantToHolomorphic E M (Int.castAddHom ℂ)) 2 z)

/-- The reversed indices compensate for the convention of the continuous
atlas, whose transition sends the coefficient in chart j to chart i. -/
def lineOfPrimitive : LineCocycle E M M where
  domain := U
  indexAt := id
  mem_domain := hU
  factor := fun i j x ↦ (Exp (transition f j i x)).val
  regular := by
    intro i j
    have he : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ Complex.exp (w * period)) :=
      ((Complex.contDiff_exp (𝕜 := ℂ)).comp
        ((contDiff_id : ContDiff ℂ ∞ (fun w : ℂ ↦ w)).mul contDiff_const)).contMDiff
    exact (he.comp_contMDiffOn (regular_transition f j i)).mono fun _ h ↦ ⟨h.2,h.1⟩
  self := by
    intro i x hi
    have h : Exp (transition f i i x) = 1 :=
      mul_left_cancel ((exp_transition f hf i i i x hi hi hi).symm.trans (mul_one _).symm)
    rw [h]
    rfl
  comp := by
    intro i j k x hi hj hk
    rw [exp_transition f hf k j i x hk hj hi,Units.val_mul]

open ContinuousAtlas

theorem continuous_edges_lineOfPrimitive :
    cm U (ExponentialSequence.exponential (TopCat.of M)) 1
      (cm U (holomorphicToContinuous E M) 1 f) =
      edges (X := TopCat.of M) (lineOfPrimitive hU f hf).continuousCocycle := by
  funext t
  apply Subtype.ext
  funext x
  apply congrArg Additive.ofMul
  apply Units.ext
  rw [(lineOfPrimitive hU f hf).continuousCocycle_val (x.property 0) (x.property 1)]
  exact congrArg (fun w ↦ (Exp w).val) (transition_apply f t x).symm

end ComplexGeometry.HolomorphicCech
