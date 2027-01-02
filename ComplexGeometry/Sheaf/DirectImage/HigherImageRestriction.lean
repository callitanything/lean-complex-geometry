module

import ComplexGeometry.Sheaf.Module.Gluing.OpenMapComparison
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalDerivedMap
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalRepresentative

/-!
# Compatibility of higher direct images with shrinking a tube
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
  {U V : Opens Y} (q : ℕ)

theorem isIso_restrict_derived (a : L ⟶ M) (ha : IsIso ((resF (pre f U) A).map a)) :
    IsIso ((resF U R).map (((direct σ).rightDerived q).map a)) := by
  rw [← imageMap_global, imageMap]
  infer_instance

theorem imageMap_eq_of_comp (g : restrict (pre f U) L ⟶ restrict (pre f U) M)
    (a : M ⟶ N) (b : L ⟶ N)
    (h : g ≫ (resF (pre f U) A).map a = (resF (pre f U) A).map b) :
    imageMap σ U q g ≫ (resF U R).map (((direct σ).rightDerived q).map a) =
      (resF U R).map (((direct σ).rightDerived q).map b) := by
  rw [← imageMap_global, ← imageMap_comp, h, imageMap_global]

/-- A local morphism on a tube induces the same maps on smaller opens
whether the tube is shrunk before or after taking a higher direct image. -/
theorem imageMap_restrictsTo {g : restrict (pre f U) L ⟶ restrict (pre f U) M}
    {k : restrict (pre f V) L ⟶ restrict (pre f V) M}
    (i : V ≤ U) (h : RestrictsTo g (pre_le f i) k) :
    RestrictsTo (imageMap σ U q g) i (imageMap σ V q k) := by
  obtain ⟨P,a,b,ha,hg,hk⟩ := (restrictsTo_iff_exists_comp _).mp h
  exact restrictsTo_of_comp i (((direct σ).rightDerived q).map a)
    (((direct σ).rightDerived q).map b) (isIso_restrict_derived σ q a ha)
      (imageMap_eq_of_comp σ q g a b hg) (imageMap_eq_of_comp σ q k a b hk)

end OpenImage

end ComplexGeometry
