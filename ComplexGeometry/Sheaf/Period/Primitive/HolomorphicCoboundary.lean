module

public import ComplexGeometry.Sheaf.Function.HolomorphicPrimitive
public import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ANNS.ChapterII.TransitionEdges

/-!
# Holomorphic coboundaries of locally constant cocycles
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open ANNS.ChapterII Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {P : Type} [AddCommGroup P] {ι : Type} {U : ι → Opens X}

set_option backward.isDefEq.respectTransparency false in
theorem exists_holomorphic_coboundary (k : P →+ ℂ)
    (z : A (GX (TopCat.of X) P) U 1)
    (g : ι → X → ℂ) (hg : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) x)
    (he : ∀ i j x, x ∈ U i → x ∈ U j → k (Transition.value z i j x) = g j x - g i x) :
    ∃ v : A (holomorphicAdditiveSheaf E X) U 0,
      d (holomorphicAdditiveSheaf E X) U 0 v = cm U (constantToHolomorphic E X k) 1 z := by
  let F := holomorphicAdditiveSheaf E X
  let v : A F U 0 := fun t ↦ (show HolomorphicFunction E (meet (X := TopCat.of X) U t) from
    ⟨fun x ↦ g (t 0) x.val, fun x ↦ contMDiffAt_subtype_iff.mpr
      (hg (t 0) x.val (x.property 0))⟩)
  refine ⟨v, ?_⟩
  funext t
  obtain ⟨i, j, rfl⟩ : ∃ i j, t = ![i,j] :=
    ⟨t 0, t 1, by funext l; fin_cases l <;> rfl⟩
  let W := meet (X := TopCat.of X) U ![i,j]
  have hi : W ≤ U i := fun _ hx ↦ hx 0
  have hj : W ≤ U j := fun _ hx ↦ hx 1
  change (_ : HolomorphicFunction E W) = _
  ext x
  have hd := congrArg (fun q : HolomorphicFunction E W ↦ q x)
    (delta_zero F.obj U v i j hi hj)
  change ((show HolomorphicFunction E W from d F U 0 v ![i,j]) x) = _ at hd
  rw [hd]
  have h := he i j x.val (hi x.property) (hj x.property)
  exact h.symm.trans (congrArg k (Transition.value_eq z ![i,j] x))

end ComplexGeometry
