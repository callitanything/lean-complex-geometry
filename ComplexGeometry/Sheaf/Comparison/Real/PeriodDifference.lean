module

public import ComplexGeometry.Sheaf.Comparison.Real.SquaredNorm
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic

/-!
# Holomorphic cochains from local primitives with constant jumps
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

open scoped ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {U : X → Opens X}
  {P : Type} [AddCommGroup P]

theorem isLocallyConstant_period_difference
    (t : A (GX (TopCat.of X) P) U 1) (φ : P →+ ℂ) (g : X → X → ℂ)
    (he : ∀ i j p, p ∈ U i → p ∈ U j → φ (Transition.value (X := TopCat.of X) (G := P) t i j p) = g j p - g i p)
    (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) :
    IsLocallyConstant (fun v : W ↦ g j v - g i v) := by
  have hf (v : W) : g j v - g i v =
      φ ((edge (GX (TopCat.of X) P).obj U t i j hi hj).val v) := by
    rw [← he i j v (hi v.property) (hj v.property),Transition.value_edge t i j hi hj v]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  filter_upwards [(edge (GX (TopCat.of X) P).obj U t i j hi hj).property.eventually_eq v]
    with u hu
  exact (hf u).trans ((congrArg φ hu).trans (hf v).symm)

theorem exists_squareDifference_cochain
    (g : X → X → ℂ) (hg : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) x)
    (hl : ∀ (W : Opens X) (i j : X) (_ : W ≤ U i) (_ : W ≤ U j),
      IsLocallyConstant (fun v : W ↦ g j v - g i v)) :
    ∃ z : A (holomorphicAdditiveSheaf E X) U 1, HasSquareImaginaryDifference z ∧
      ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      holomorphicEdge z i j hi hj v = squareDifference (g i v) (g j v) := by
  let z : A (holomorphicAdditiveSheaf E X) U 1 := fun t ↦ by
    let W := meet (X := TopCat.of X) U t
    let f (k : Fin 2) : W → ℂ := fun v ↦ g (t k) v
    have hf (k : Fin 2) : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f k) :=
      fun v ↦ contMDiffAt_subtype_iff.mpr (hg (t k) v (v.property k))
    have hd := contMDiff_of_locallyConstant E W
      (hl W (t 0) (t 1) (fun _ h ↦ h 0) (fun _ h ↦ h 1)) (starRingEnd ℂ).toAddMonoidHom
    exact (show HolomorphicFunction E W from
      ⟨fun v ↦ squareDifference (f 0 v) (f 1 v),
        (contMDiff_const.mul hd).mul ((hf 1).add (hf 0))⟩)
  refine ⟨z,?_,fun _ _ _ _ _ _ ↦ rfl⟩
  let G : ∀ i, HolomorphicFunction E (U i) :=
    fun i ↦ ⟨fun v ↦ g i v,fun v ↦ contMDiffAt_subtype_iff.mpr (hg i v v.property)⟩
  exact ⟨G,fun W i j hi hj ↦ ⟨hl W i j hi hj,fun v ↦ squareDifference_im (g i v) (g j v)⟩⟩

end ComplexGeometry
