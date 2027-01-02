module

public import ComplexGeometry.Topology.Homology.Singular.SingularQuotient
import ComplexGeometry.Topology.Homology.Singular.SingularEdge

/-!
# Generation of singular one-cycles by loops on a possibly disconnected space
-/

public section

open Filter Function Set
open unitInterval
open scoped Topology

namespace ComplexGeometry

namespace Singular

variable {X : Type*} [TopologicalSpace X]

/-- Close the edges at a separate point in each path component. The endpoint
correction vanishes on cycles. -/
theorem cycles_le_of_loop_edges (S : AddSubgroup (EdgeQuotient X))
    (h : ∀ (x : X) (p : Path x x), edge p.toContinuousMap ∈ S) : Cycles X ≤ S := by
  classical
  let o (x : X) : X := (ZerothHomotopy.mk x).out
  have hp (x : X) : Joined (o x) x := Quotient.exact (Quotient.out_eq (ZerothHomotopy.mk x))
  let P (x : X) : Path (o x) x := (hp x).some
  let q := QuotientAddGroup.mk' S
  let t := FreeAddCommGroup.lift (fun x ↦ edge (P x).toContinuousMap)
  have he : q = q.comp (t.comp (boundary X)) := by
    apply edge_hom_ext
    intro u
    have ho : o (u 0) = o (u 1) :=
      congrArg Quotient.out (ZerothHomotopy.sound (edgePath u))
    let v : Path (o (u 0)) (u 1) := (P (u 1)).cast ho rfl
    let l : Path (o (u 0)) (o (u 0)) := ((P (u 0)).trans (edgePath u)).trans v.symm
    have hl : q (edge l.toContinuousMap) = 0 := QuotientAddGroup.eq_zero_iff _ |>.mpr (h _ l)
    have hv : v.toContinuousMap = (P (u 1)).toContinuousMap := by
      ext z
      exact congrFun (Path.cast_coe (P (u 1)) ho rfl) z
    rw [show l = ((P (u 0)).trans (edgePath u)).trans v.symm from rfl,
      edge_trans, edge_trans, edge_symm, hv] at hl
    change q (edge u) = q (t (boundary X (edge u)))
    rw [boundary_edge, map_sub]
    simp only [t, FreeAddCommGroup.lift_apply_of, map_sub, map_add] at hl ⊢
    change q (edge (P (u 0)).toContinuousMap) + q (edge u) -
      q (edge (P (u 1)).toContinuousMap) = 0 at hl
    apply sub_eq_zero.mp
    calc
      q (edge u) - (q (edge (P (u 1)).toContinuousMap) -
          q (edge (P (u 0)).toContinuousMap)) =
          q (edge (P (u 0)).toContinuousMap) + q (edge u) -
            q (edge (P (u 1)).toContinuousMap) := by abel
      _ = 0 := hl
  intro z hz
  have hq : q z = 0 := by
    rw [he]
    change q (t (boundary X z)) = 0
    change boundary X z = 0 at hz
    rw [hz, map_zero, map_zero]
  exact (QuotientAddGroup.eq_zero_iff z).mp hq

end Singular

end ComplexGeometry
