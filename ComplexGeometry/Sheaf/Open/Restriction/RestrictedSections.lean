module

public import Oka.OpenDirect

/-!
# Local morphisms on sections over smaller opens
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

variable {U V W : Opens X}
  (g : restrict U L ⟶ restrict U M)
  (k : restrict U M ⟶ restrict U N)

/-- Evaluate a morphism on the open subspace on sections of an ambient open. -/
def onSections (i : V ≤ U) (s : Sec L V) : Sec M V :=
  rst M (down_le U i)
    (action g (down U V) (rst L (Stein.Open.cut U V) s))

theorem onSections_restrict (j : W ≤ V) (i : V ≤ U) (s : Sec L V) :
    rst M j (onSections g i s) = onSections g (j.trans i) (rst L j s) := by
  have he : down U W ≤ down U V := fun _ hx ↦ j hx
  have hn : rst M (up_mono U he)
      (action g (down U V) (rst L (Stein.Open.cut U V) s)) =
      action g (down U W) (rst L (up_mono U he) (rst L (Stein.Open.cut U V) s)) :=
    (action_res g he _).symm
  rw [rst_rst] at hn
  unfold onSections
  erw [rst_rst M, rst_rst L, ← hn, rst_rst M]

theorem onSections_comp (i : V ≤ U) (s : Sec L V) :
    onSections (g ≫ k) i s = onSections k i (onSections g i s) := by
  unfold onSections
  erw [rst_rst M, rst_id M]
  rfl

theorem onSections_id (i : V ≤ U) (s : Sec L V) :
    onSections (𝟙 (restrict U L)) i s = s := by
  change rst L (down_le U i) (rst L (Stein.Open.cut U V) s) = s
  rw [rst_rst, rst_id]

theorem onSections_global (a : L ⟶ M) (i : V ≤ U) (s : Sec L V) :
    onSections ((resF U A).map a) i s = action a V s := by
  change rst M (down_le U i) (action a _ (rst L (Stein.Open.cut U V) s)) = _
  rw [action_res, rst_rst, rst_id]

theorem onSections_zero (i : V ≤ U) : onSections g i 0 = 0 := by
  unfold onSections
  erw [rst_zero, map_zero (action g _), rst_zero]

end OpenImage

end ComplexGeometry
