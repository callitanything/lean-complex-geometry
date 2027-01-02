module

import ComplexGeometry.Sheaf.Comparison.Real.PeriodArea
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Sheaf.Comparison.Real.SquareImaginary
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative
import ComplexGeometry.Sheaf.Comparison.Real.CechRefinement
import ComplexGeometry.Sheaf.Comparison.Real.NonrealClass

/-!
# A representative exhibiting the alternating period relation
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

variable {X P : Type} [TopologicalSpace X] [AddCommGroup P]
  {U V : X → Opens X}

theorem transition_value_pull (r : Refinement (X := TopCat.of X) U V)
    (t : A (GX (TopCat.of X) P) U 1)
    (i j p : X) (hi : p ∈ V i) (hj : p ∈ V j) :
    Transition.value (X := TopCat.of X) (G := P) (pull (GX (TopCat.of X) P).obj r 1 t) i j p =
      Transition.value (X := TopCat.of X) (G := P) t (r.index i) (r.index j) p := by
  let W := V i ⊓ V j
  let v : W := ⟨p,hi,hj⟩
  have hi' : V i ⊓ V j ≤ V i := inf_le_left
  have hj' : V i ⊓ V j ≤ V j := inf_le_right
  refine (Transition.value_edge (X := TopCat.of X) (pull (GX (TopCat.of X) P).obj r 1 t)
    i j hi' hj' v).trans ?_
  rw [edge_pull]
  exact (Transition.value_edge t _ _ (hi'.trans (r.le i)) (hj'.trans (r.le j)) v).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [PreconnectedSpace X]

/-- Both cochains live on the same cover. Only the period cochain
is required to be closed. -/
theorem HasSquareImaginaryComparison.exists_period_area_cochain
    (h : HasSquareImaginaryComparison E X)
    (hb : firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞))
    (y : Hs (GX (TopCat.of X) P) 1) (φ : P →+ ℂ)
    (hφ : constantHolomorphicClass E X φ 1 y = 0) :
    ∃ (U : X → Opens X) (hu : iSup U = ⊤)
      (t : A (GX (TopCat.of X) P) U 1) (ht : d (GX (TopCat.of X) P) U 1 t = 0)
      (c : A (GX (TopCat.of X) ℝ) U 1) (a : ℝ),
      kappa (GX (TopCat.of X) P) 1 hu (cl t ht) = y ∧ a ≠ 0 ∧
      ∀ i j k p, p ∈ U i → p ∈ U j → p ∈ U k →
        Transition.value (X := TopCat.of X) (G := ℝ) c i j p +
        Transition.value (X := TopCat.of X) (G := ℝ) c j k p -
        Transition.value (X := TopCat.of X) (G := ℝ) c i k p = a *
          (φ (Transition.value (X := TopCat.of X) (G := P) t j k p) *
            conj (φ (Transition.value (X := TopCat.of X) (G := P) t i j p))).im := by
  let F := GX (TopCat.of X) P
  obtain ⟨U,hU,hu,t,ht,he⟩ := exists_centered_cech_one F y
  obtain ⟨D,hD,hd,w,hw,hn⟩ := exists_nonreal_holomorphicCechClass hb
  let W := fun i ↦ U i ⊓ D i
  have hW : iSup W = ⊤ :=
    top_unique fun i _ ↦ Opens.mem_iSup.mpr ⟨i,hU i,hD i⟩
  let r : Refinement (X := TopCat.of X) U W := ⟨id,fun _ ↦ inf_le_left⟩
  let s : Refinement (X := TopCat.of X) D W := ⟨id,fun _ ↦ inf_le_right⟩
  have h₁ : holomorphicCechClass hW (pull_holomorphicCochain_closed s hw) ∉
      realPeriodImage E X 1 := by rwa [holomorphicCechClass_pull s hd hW hw]
  let t' := pull F.obj r 1 t
  have ht' : d F W 1 t' = 0 := by unfold t'; rw [d_pull r t,ht,map_zero]
  have he' : kappa F 1 hW (cl t' ht') = y := by
    unfold t'
    rw [← cl_pull r t ht,kappa_refine]
    exact he
  obtain ⟨a,ha,V,hv,f,hf,c,hc⟩ := h.exists_period_area hW
    (pull_holomorphicCochain_closed s hw) h₁ ht' φ (by rwa [he'])
  let l : Refinement (X := TopCat.of X) W V := ⟨f,hf⟩
  refine ⟨V,hv,pull F.obj l 1 t',by rw [d_pull l t',ht',map_zero],c,a,?_,ha,
    fun i j k p hi hj hk ↦ ?_⟩
  · rw [← cl_pull l t' ht',kappa_refine]
    exact he'
  · rw [transition_value_pull l t' j k p hj hk,transition_value_pull l t' i j p hi hj]
    exact hc i j k p hi hj hk

end ComplexGeometry
