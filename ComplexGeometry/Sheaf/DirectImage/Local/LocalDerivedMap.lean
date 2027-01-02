module

public import ComplexGeometry.Sheaf.Open.Restriction.OpenScalarAction
import ComplexGeometry.Sheaf.Open.Restriction.OpenDerivedNaturality
import ComplexGeometry.Algebra.Homological.Boundary.DerivedScalar

/-!
# Applying a higher direct image to a morphism on one tube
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

variable {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj A)
  (U : Opens Y) (q : ℕ)

/-- A morphism on the inverse image of an open induces a morphism
between the restrictions of the two higher direct images. -/
def imageMap (g : restrict (pre f U) L ⟶ restrict (pre f U) M) :
    restrict U (((direct σ).rightDerived q).obj L) ⟶
      restrict U (((direct σ).rightDerived q).obj M) :=
  (open_base_change σ U L q).hom ≫
    ((direct (partHom σ U)).rightDerived q).map g ≫
      (open_base_change σ U M q).inv

theorem imageMap_comp (g : restrict (pre f U) L ⟶ restrict (pre f U) M)
    (k : restrict (pre f U) M ⟶ restrict (pre f U) N) :
    imageMap σ U q (g ≫ k) = imageMap σ U q g ≫ imageMap σ U q k := by
  simp [imageMap]

theorem imageMap_id :
    imageMap σ U q (𝟙 (restrict (pre f U) L)) = 𝟙 _ := by
  simp [imageMap]

def imageIso (e : restrict (pre f U) L ≅ restrict (pre f U) M) :
    restrict U (((direct σ).rightDerived q).obj L) ≅
      restrict U (((direct σ).rightDerived q).obj M) where
  hom := imageMap σ U q e.hom
  inv := imageMap σ U q e.inv
  hom_inv_id := by rw [← imageMap_comp, e.hom_inv_id, imageMap_id]
  inv_hom_id := by rw [← imageMap_comp, e.inv_hom_id, imageMap_id]

theorem imageMap_global (g : L ⟶ M) :
    imageMap σ U q ((resF (pre f U) A).map g) =
      (resF U R).map (((direct σ).rightDerived q).map g) := by
  have h := derived_naturality _ _ _ _ (commute σ U) g q
  apply (cancel_mono (open_base_change σ U M q).hom).mp
  simp only [imageMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact h.symm

variable (hA : ∀ (V : Opens X) (a b : Coeff A V), a * b = b * a)
  (hR : ∀ (V : Opens Y) (a b : Coeff R V), a * b = b * a)

theorem imageMap_scalar (a : Coeff R U) :
    imageMap σ U q ((scalar hA _ (pull σ U a)).app (restrict (pre f U) M)) =
      (scalar hR U a).app (restrict U (((direct σ).rightDerived q).obj M)) := by
  let e := open_base_change σ U M q
  have h := rightDerived_map_natural_end _ _ _ (direct_scalar hA hR σ U a)
    (restrict (pre f U) M) q
  rw [imageMap, h, ← Category.assoc]
  have hn : e.hom ≫ (scalar hR U a).app _ = (scalar hR U a).app _ ≫ e.hom :=
    (scalar hR U a).naturality e.hom
  erw [hn, Category.assoc, e.hom_inv_id, Category.comp_id]
  rfl

theorem imageIso_equation (g : L ⟶ M) (a : Coeff R U)
    (e : restrict (pre f U) M ≅ restrict (pre f U) L)
    (h : e.hom ≫ (resF (pre f U) A).map g =
      (scalar hA _ (pull σ U a)).app (restrict (pre f U) M)) :
    (imageIso σ U q e).hom ≫ (resF U R).map (((direct σ).rightDerived q).map g) =
      (scalar hR U a).app (restrict U (((direct σ).rightDerived q).obj M)) := by
  rw [← imageMap_global]
  exact ((imageMap_comp σ U q e.hom _).symm.trans (congrArg (imageMap σ U q) h)).trans
    (imageMap_scalar σ U q hA hR a)

end OpenImage

end ComplexGeometry
