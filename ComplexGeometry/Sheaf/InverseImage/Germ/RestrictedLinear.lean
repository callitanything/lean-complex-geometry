module

public import ComplexGeometry.Sheaf.Open.Restriction.RestrictedSections
public import ComplexGeometry.Sheaf.Open.Restriction.OpenScalarAction

/-!
# Linearity of a map on restricted sections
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

theorem onSections_add (i : V ≤ U) (s t : Sec L V) :
    onSections g i (s + t) = onSections g i s + onSections g i t := by
  have h : rst L (Stein.Open.cut U V) (s + t) =
      rst L (Stein.Open.cut U V) s + rst L (Stein.Open.cut U V) t := map_add _ _ _
  unfold onSections
  erw [h, map_add (action g _)]
  exact map_add _ _ _

theorem onSections_smul (i : V ≤ U) (a : Coeff A V) (s : Sec L V) :
    onSections g i (a • s) = a • onSections g i s := by
  unfold onSections
  erw [rst_smul L, map_smul (action g _), rst_smul M, Oka.Transfer.rr, ρ_id]

def sectionsMap (i : V ≤ U) : Sec L V →ₗ[Coeff A V] Sec M V where
  toFun := onSections g i
  map_add' := onSections_add g i
  map_smul' := onSections_smul g i

theorem onSections_scalar
    (hA : ∀ (D : Opens X) (a b : Coeff A D), a * b = b * a)
    (a : Coeff A U) (i : V ≤ U) (s : Sec L V) :
    onSections ((scalar hA U a).app (restrict U L)) i s = ρ A i a • s := by
  change rst L (down_le U i) (ρ A (up_le U (Y := down U V)) a • rst L (Stein.Open.cut U V) s) = _
  rw [rst_smul, Oka.Transfer.rr, rst_rst, rst_id]

def sectionsEquiv (e : restrict U L ≅ restrict U M) (i : V ≤ U) :
    Sec L V ≃ₗ[Coeff A V] Sec M V where
  toLinearMap := sectionsMap e.hom i
  invFun := onSections e.inv i
  left_inv s := by
    change onSections e.inv i (onSections e.hom i s) = s
    rw [← onSections_comp, e.hom_inv_id, onSections_id]
  right_inv s := by
    change onSections e.hom i (onSections e.inv i s) = s
    rw [← onSections_comp, e.inv_hom_id, onSections_id]

end OpenImage

end ComplexGeometry
