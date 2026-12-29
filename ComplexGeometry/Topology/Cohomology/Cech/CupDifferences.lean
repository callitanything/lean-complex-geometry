module

public import ComplexGeometry.Topology.Cohomology.Cech.CupPrimitive
public import ComplexGeometry.Topology.Cohomology.Cech.EdgeConstancy

/-!
# Differences of the three local primitives on an overlap
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial
open Filter TopologicalSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]

/-- The correction by the second primitive is essential on a double overlap.
The statement holds independently on each path component. -/
theorem isLocallyConstant_cup_difference {U V W : Opens X} (hU : W ≤ U) (hV : W ≤ V)
    {a b w : Cochain (singularSet X) ℚ 1} {f g k l m : X → ℚ}
    (hf : IsEdgePrimitiveOn U a f) (hg : IsEdgePrimitiveOn V a g)
    (hk : IsEdgePrimitiveOn V b k)
    (hl : IsEdgePrimitiveOn U (fun s ↦ w s - f (edgeEquiv X s 0) * b s) l)
    (hm : IsEdgePrimitiveOn V (fun s ↦ w s - g (edgeEquiv X s 0) * b s) m) :
    IsLocallyConstant (fun x : W ↦ m x - l x + (g x - f x) * k x) := by
  apply isLocallyConstant_of_edges (U := W) (fun x ↦ m x - l x + (g x - f x) * k x)
  intro s hs
  have hu : ∀ y, s.down.hom y ∈ U := fun t ↦ hU (hs t)
  have hv : ∀ y, s.down.hom y ∈ V := fun t ↦ hV (hs t)
  rw [sub_eq_iff_eq_add.mp (hf s hu), sub_eq_iff_eq_add.mp (hg s hv),
    sub_eq_iff_eq_add.mp (hk s hv), sub_eq_iff_eq_add.mp (hl s hu),
    sub_eq_iff_eq_add.mp (hm s hv)]
  ring

theorem cup_difference_add {ι : Type} (f g k : ι → ℚ) (i j l : ι) :
    (k j - k i + (f j - f i) * g j) + (k l - k j + (f l - f j) * g l) +
      (f j - f i) * (g l - g j) = k l - k i + (f l - f i) * g l := by
  ring

end ComplexGeometry.Singular
