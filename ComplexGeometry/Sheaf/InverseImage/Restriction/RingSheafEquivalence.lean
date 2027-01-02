module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Sheaf.Module.Frame.RestrictedFrame

/-!
# Changing scalars along an isomorphism of sheaves of rings
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X : Type} [TopologicalSpace X]
  {R S : TopCat.Sheaf RingCat.{0} (TopCat.of X)} (e : R ≅ S)

open SheafOfModules

theorem roundTrip_scalar (V : (Opens X)ᵒᵖ) (r : R.obj.obj V) :
    e.inv.hom.app V (e.hom.hom.app V r) = r := by
  exact congrArg (fun f : R ⟶ R ↦ f.hom.app V r) e.hom_inv_id

def roundTrip (M : SheafOfModules.{0} R) :
    M ≅ (restrictScalars e.inv ⋙ restrictScalars e.hom).obj M where
  hom := ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (fun V r m ↦ by
    exact congrArg (fun a : R.obj.obj V ↦ a • m) (roundTrip_scalar e V r).symm)⟩
  inv := ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) (fun V r m ↦ by
    exact congrArg (fun a : R.obj.obj V ↦ a • (show M.val.obj V from m)) (roundTrip_scalar e V r))⟩
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

def roundTripIso :
    𝟭 (SheafOfModules.{0} R) ≅ restrictScalars e.inv ⋙ restrictScalars e.hom :=
  NatIso.ofComponents (roundTrip e) (by intros; ext; rfl)

/-- Restricting scalars along an isomorphism of ring sheaves is an equivalence. -/
def scalarEquivalence : SheafOfModules.{0} S ≌ SheafOfModules.{0} R :=
  CategoryTheory.Equivalence.mk' (restrictScalars e.hom) (restrictScalars e.inv)
    (roundTripIso e.symm) (roundTripIso e).symm (by intro M; ext; rfl)

theorem injective_restrictScalars (M : SheafOfModules.{0} S) [CategoryTheory.Injective M] :
    CategoryTheory.Injective ((restrictScalars e.hom).obj M) :=
  ((scalarEquivalence e).map_injective_iff M).mpr inferInstance

end HolomorphicOpen

end ComplexGeometry
