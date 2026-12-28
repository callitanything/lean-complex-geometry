module

public import ComplexGeometry.Sheaf.Open.Restriction.RestrictedSections

/-!
# Determination of a local morphism by its action on ambient opens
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

variable {U V : Opens X} (g : restrict U L ⟶ restrict U M)

theorem onSections_up (W : Opens U) (s : Sec L (up U W)) :
    onSections g (up_le U (Y := W)) s = action g W s := by
  let i := lift U (le_refl (up U W))
  have he : action g (down U (up U W)) (rst L (Stein.Open.cut U _) s) =
      rst M (up_mono U i) (action g W s) := action_res g i s
  unfold onSections
  erw [he,rst_rst,rst_id]

theorem ext_onSections (k : restrict U L ⟶ restrict U M)
    (h : ∀ (V : Opens X) (i : V ≤ U) (s : Sec L V), onSections g i s = onSections k i s) :
    g = k := by
  ext W s
  exact (onSections_up g W.unop s).symm.trans
    ((h (up U W.unop) (up_le U) s).trans (onSections_up k W.unop s))

end OpenImage

end ComplexGeometry
