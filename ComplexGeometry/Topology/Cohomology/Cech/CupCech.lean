module

public import ComplexGeometry.Topology.Cohomology.Cech.EdgeConstancy
public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition
public import ComplexGeometry.Topology.Cohomology.Cech.CechDegreeOne
public import ANNS.ChapterII.SingularEdgeCover
public import ANNS.ChapterII.TransitionEdges
public import ComplexGeometry.Topology.Cohomology.Cech.EdgePrimitive

/-!
# The Čech class of differences of singular primitives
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
  {G : Type} [AddCommGroup G] {a : SC (G := G) (singularSet X) 1} {f : ι → X → G}
  (hf : ∀ i, IsEdgePrimitiveOn (U i) a.val (f i))

/-- Differences on the overlap, in the order final minus initial. -/
def edgeCech : A (GX X G) U 1 := fun t ↦
  ⟨fun p ↦ f (t 1) p - f (t 0) p,
    IsEdgePrimitiveOn.isLocallyConstant_sub (U := U (t 0)) (V := U (t 1)) (W := meet U t)
      (fun _ h ↦ h 0) (fun _ h ↦ h 1) (hf _) (hf _)⟩

theorem edgeCech_value (i j : ι) (p : X) (hi : p ∈ U i) (hj : p ∈ U j) :
    Transition.value (edgeCech hf) i j p = f j p - f i p :=
  transition_value_of_formula (f := fun i j p ↦ f j p - f i p) (fun _ _ ↦ rfl) i j p hi hj

theorem edgeCech_closed : d (GX X G) U 1 (edgeCech hf) = 0 := by
  apply Transition.closed_of_add
  intro i j k p hi hj hk
  rw [edgeCech_value hf i j p hi hj, edgeCech_value hf j k p hj hk,
    edgeCech_value hf i k p hi hk]
  abel

theorem toSingular_edgeCech (hU : iSup U = ⊤) :
    toSingular hU G 1 (cl (edgeCech hf) (edgeCech_closed hf)) = -ordinaryClass X G 1 a :=
  toSingular_eq_neg_of_values hU _ _ a f (fun _ _ ↦ rfl) hf

end ComplexGeometry.Singular
