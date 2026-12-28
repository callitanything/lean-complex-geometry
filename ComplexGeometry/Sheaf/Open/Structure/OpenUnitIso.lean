module

public import ComplexGeometry.Sheaf.Open.Structure.OpenInclusionUnit

/-!
# The unit for an open inclusion becomes invertible on the open
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {L M N : SheafOfModules.{0} A}

variable {U V : Opens X} (i : V ≤ U) (M : SheafOfModules.{0} A)

/-- Inverse to the unit on any smaller open. -/
def inclusionRetract :
    restrict V (push (inclusionMap U A) (restrict U M)) ⟶ restrict V M where
  val := {
    app W := ModuleCat.ofHom
      (X := Sec (restrict V (push (inclusionMap U A) (restrict U M))) W.unop)
      (Y := Sec (restrict V M) W.unop) {
        toFun := rst M (down_le U ((up_le V (Y := W.unop)).trans i))
        map_add' := fun a b ↦ Stein.Thickening.rst_add M _ _ _
        map_smul' := by
          intro r a
          exact (rst_smul M (down_le U ((up_le V (Y := W.unop)).trans i))
            (ρ A (Stein.Open.cut U _) r) a).trans (by erw [Transfer.rr,ρ_id]; rfl) }
    naturality := by
      intro W T k
      ext a
      exact (rst_rst M (down_le U ((up_le V (Y := T.unop)).trans i))
        (up_mono U (down_mono U (up_mono V k.unop.le))) a).trans
        (rst_rst M (up_mono V k.unop.le) (down_le U ((up_le V).trans i)) a).symm }

include i in
theorem isIso_inclusionUnit :
    IsIso ((resF V A).map (inclusionUnit U M)) := by
  refine ⟨inclusionRetract i M,?_,?_⟩
  · ext W s
    exact (rst_rst M (down_le U ((up_le V (Y := W.unop)).trans i)) (Stein.Open.cut U _) s).trans
      (rst_id M s)
  · ext W s
    exact (rst_rst M (Stein.Open.cut U _) (down_le U ((up_le V (Y := W.unop)).trans i)) s).trans
      (rst_id M (show Sec M (up U (down U (up V W.unop))) from s))

end OpenImage

end ComplexGeometry
