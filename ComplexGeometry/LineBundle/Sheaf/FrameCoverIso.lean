module

public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalComparison
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Reconstruct a line bundle from local frames of a holomorphic module

The module isomorphism sends each local frame of the cocycle to
the prescribed module frame on its domain and on all smaller opens.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

namespace FrameCover

variable {ι : Type*} (C : FrameCover N ι) {U : Opens X} {i : ι}

theorem locally_bijective (U : Opens X) (x : X) (hx : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ Bijective (C.read V) :=
  ⟨U ⊓ C.domain (C.indexAt x), ⟨hx, C.mem_domain x⟩, inf_le_left,
    C.bijective_read inf_le_right⟩

/-- The comparison points from geometric sections to module sections. -/
def moduleIso : C.line.moduleSheaf ≅ N :=
  (isoOfBasis (N := N) (P := C.line.moduleSheaf) C.read
    (fun _ _ i s ↦ C.read_restrict i s) C.locally_bijective).symm

theorem moduleIso_inv_apply (v : onOpen N U) :
    (show C.line.sectionsOn U from C.moduleIso.inv.val.app (op U) v) = C.read U v :=
  isoOfBasis_hom_apply (N := N) (P := C.line.moduleSheaf) C.read
    (fun _ _ i s ↦ C.read_restrict i s) C.locally_bijective U v

theorem moduleIso_inv_restrict_frame (h : U ≤ C.domain i) :
    (show C.line.sectionsOn U from
      C.moduleIso.inv.val.app (op U) (restrict N h (C.frame i))) = C.line.localFrame h := by
  rw [C.moduleIso_inv_apply, ← C.read_restrict]
  rfl

theorem moduleIso_hom_localFrame (h : U ≤ C.domain i) :
    (show onOpen N U from C.moduleIso.hom.val.app (op U) (C.line.localFrame h)) =
      restrict N h (C.frame i) := by
  rw [← C.moduleIso_inv_restrict_frame h]
  exact congrArg (fun a : N ⟶ N ↦ a.val.app (op U) (restrict N h (C.frame i)))
    C.moduleIso.inv_hom_id

end FrameCover

theorem exists_line_of_local_frames
    (h : ∀ x : X, ∃ (U : Opens X), x ∈ U ∧ ∃ s : onOpen N U, IsFrame N s) :
    ∃ L : LineCocycle E X X, Nonempty (L.moduleSheaf ≅ N) := by
  choose U hx s hs using h
  let C : FrameCover N X := ⟨U, id, hx, s, hs⟩
  exact ⟨C.line, ⟨C.moduleIso⟩⟩

end ComplexGeometry.HolomorphicModule
