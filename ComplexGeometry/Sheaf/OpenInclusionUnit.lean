module

public import Oka.OpenDirect

/-!
# A global comparison morphism for restriction to an open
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

/-- The open inclusion with source the subspace of the open. -/
abbrev inclusion (U : Opens X) : TopCat.of U ⟶ TopCat.of X :=
  TopCat.ofHom (ContinuousMap.mk Subtype.val continuous_subtypeVal)

variable (U : Opens X)

/-- Restriction of each scalar to the intersection with the open. -/
def inclusionMap (A : TopCat.Sheaf RingCat.{0} (TopCat.of X)) :
    A ⟶ ((Opens.map (inclusion U)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology U)).obj (ring U A) where
  hom := {
    app V := RingCat.ofHom (ρ A (Stein.Open.cut U V.unop))
    naturality := by
      intro V W i
      ext a
      exact (Transfer.rr (R := A) (Stein.Open.cut U W.unop) i.unop.le a).trans
        (Transfer.rr (R := A) (up_mono U (down_mono U i.unop.le)) (Stein.Open.cut U V.unop) a).symm }

/-- The morphism to the direct image of the restriction. -/
def inclusionUnit (M : SheafOfModules.{0} A) :
    M ⟶ push (inclusionMap U A) (restrict U M) where
  val := {
    app V := ModuleCat.ofHom (X := Sec M V.unop)
      (Y := Sec (push (inclusionMap U A) (restrict U M)) V.unop) {
        toFun := rst M (Stein.Open.cut U V.unop)
        map_add' := fun a b ↦ Stein.Thickening.rst_add M _ _ _
        map_smul' := fun r a ↦ rst_smul M (Stein.Open.cut U V.unop) r a }
    naturality := by
      intro V W i
      ext a
      exact (rst_rst M (Stein.Open.cut U W.unop) i.unop.le a).trans
        (rst_rst M (up_mono U (down_mono U i.unop.le)) (Stein.Open.cut U V.unop) a).symm }

end OpenImage

end ComplexGeometry
