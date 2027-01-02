module

import ComplexGeometry.Topology.Cohomology.Cech.CupCech
import ComplexGeometry.Topology.Cohomology.Cech.CupDifferences
public import ANNS.ChapterII.SingularEdgeCover
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition
public import ComplexGeometry.Topology.Homology.Singular.SingularSimplices
import ComplexGeometry.Topology.Cohomology.Cech.CupPrimitive

/-!
# A twisted lift from a vanishing product on singular cochains
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open ANNS.Integral.SimplicialCochains
open scoped Simplicial

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} [LocallyPathConnectedSpace X]
  (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1)
  (hw : ∀ s, differential (singularSet X) ℚ 1 w s =
    a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s))

include hw

/-- Contractibility is required on the members of the cover only.
No assumption on the intersections or normalization of the cocycles is used. -/
theorem exists_twistedLift_of_primitive (hU : iSup U = ⊤) (h : ∀ i, ContractibleSpace ↥(U i)) :
    ∃ (x y : A (GX X ℚ) U 1) (hx : d (GX X ℚ) U 1 x = 0) (hy : d (GX X ℚ) U 1 y = 0),
      toSingular hU ℚ 1 (cl x hx) = -ordinaryClass X ℚ 1 a ∧
      toSingular hU ℚ 1 (cl y hy) = -ordinaryClass X ℚ 1 b ∧
      ∃ c, IsTwistedLift x y c := by
  choose f g k hf hg hk using fun i ↦
    @exists_cup_primitives X _ a b w hw (U i) (h i)
  let c : A (GX X ℚ) U 1 := fun t ↦
    ⟨fun p ↦ k (t 1) p - k (t 0) p + (f (t 1) p - f (t 0) p) * g (t 1) p,
      isLocallyConstant_cup_difference (U := U (t 0)) (V := U (t 1)) (W := meet U t)
        (fun _ h ↦ h 0) (fun _ h ↦ h 1)
        (hf (t 0)) (hf (t 1)) (hg (t 1)) (hk (t 0)) (hk (t 1))⟩
  have hc (i j : ι) (p : X) (hi : p ∈ U i) (hj : p ∈ U j) :
      Transition.value c i j p = k j p - k i p + (f j p - f i p) * g j p :=
    transition_value_of_formula (f := fun i j p ↦ k j p - k i p + (f j p - f i p) * g j p)
      (fun _ _ ↦ rfl) i j p hi hj
  refine ⟨edgeCech (a := a) hf, edgeCech (a := b) hg, edgeCech_closed hf, edgeCech_closed hg,
    toSingular_edgeCech hf hU, toSingular_edgeCech hg hU, c, fun i j l p hi hj hl ↦ ?_⟩
  rw [hc i j p hi hj, hc j l p hj hl, hc i l p hi hl, edgeCech_value hf i j p hi hj,
    edgeCech_value hg j l p hj hl]
  exact cup_difference_add (fun i ↦ f i p) (fun i ↦ g i p) (fun i ↦ k i p) i j l

end ComplexGeometry.Singular
