module

public import ComplexGeometry.LineBundle.Exponential.AnalyticLogCochain
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ContinuousHolomorphic

/-!
# Exponentiating a holomorphic cochain with integral coboundary
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry.HolomorphicCech

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {I : Type} {U : I → Opens M}
  (f : A (holomorphicAdditiveSheaf E M) U 1)
  {z : A (GX (TopCat.of M) ℤ) U 2}
  (hf : d (holomorphicAdditiveSheaf E M) U 1 f =
    cm U (constantToHolomorphic E M (Int.castAddHom ℂ)) 2 z)

include hf

theorem continuous_coboundary :
    d (ExponentialSequence.scalars (TopCat.of M)) U 1 (cm U (holomorphicToContinuous E M) 1 f) =
      cm U (ExponentialSequence.incl (TopCat.of M)) 2 z := by
  rw [d_cm,hf,cm_comp,constantToHolomorphic_comp_continuous]

theorem transition_coboundary (i j k : I)
    (x : meet (X := TopCat.of M) U ![i,j,k]) :
    transition f j k x - transition f i k x + transition f i j x =
      ((z ![i,j,k]).val x : ℂ) := by
  let W := meet (X := TopCat.of M) U ![i,j,k]
  have hi : W ≤ U i := fun _ hx ↦ hx 0
  have hj : W ≤ U j := fun _ hx ↦ hx 1
  have hk : W ≤ U k := fun _ hx ↦ hx 2
  let g := cm U (holomorphicToContinuous E M) 1 f
  have h := congrArg (fun q : (ExponentialSequence.continuousValues (TopCat.of M) ℂ).group W ↦
    q.val x) (OrderedCech.delta_one _ _ g i j k hi hj hk)
  change (d (ExponentialSequence.scalars (TopCat.of M)) U 1
    (cm U (holomorphicToContinuous E M) 1 f) ![i,j,k]).val x = _ at h
  rw [continuous_coboundary f hf] at h
  have he (a b : I) (ha : x.val ∈ U a) (hb : x.val ∈ U b) :
      transition f a b x = (g ![a,b]).val
        ⟨x.val,by intro l; fin_cases l <;> assumption⟩ :=
    transition_apply f ![a,b] ⟨x.val,by intro l; fin_cases l <;> assumption⟩
  rw [he j k (hj x.property) (hk x.property),he i k (hi x.property) (hk x.property),
      he i j (hi x.property) (hj x.property)]
  exact h.symm

theorem exp_transition (i j k : I) (x : M)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    Exp (transition f i k x) = Exp (transition f i j x) * Exp (transition f j k x) := by
  let y : meet (X := TopCat.of M) U ![i,j,k] := ⟨x,by intro l; fin_cases l <;> assumption⟩
  have h := transition_coboundary f hf i j k y
  have h' : transition f i j x + transition f j k x =
      transition f i k x + ((z ![i,j,k]).val y : ℂ) := by
    rw [← h]
    dsimp [y]
    ring
  rw [← exp_add,h',exp_add,exp_int,mul_one]

end ComplexGeometry.HolomorphicCech
