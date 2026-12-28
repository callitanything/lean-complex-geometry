module

public import Oka.CechQuotient
public import Oka.LocalImage

/-!
# The quotient of pushed cocycles by locally defined boundaries
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Resolution
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

theorem classProjection_epi : Epi (Cech.π σ J 1) := by
  exact epi_of_lifts (Cech.π σ J 1) (fun _ s ↦ Cech.lift_class σ J 1 s)

theorem proj_classProjection :
    (direct σ).map (proj J 0) ≫ Cech.π σ J 1 = 0 := by
  ext U x
  change action ((direct σ).map (proj J 0) ≫ Cech.π σ J 1) U.unop x = 0
  rw [← action_comp]
  apply Cech.global_boundary σ
  change ∃ y, action (proj J 0) (pre f U.unop) y = _
  exact ⟨upstairs σ (term J 0) U.unop x, rfl⟩

/-- The first higher direct image is the local quotient by the boundaries. -/
def quotientRow : ShortComplex (SheafOfModules.{0} S) :=
  ShortComplex.mk ((direct σ).map (proj J 0)) (Cech.π σ J 1) (proj_classProjection σ J)

theorem quotientRow_exact : (quotientRow σ J).Exact := by
  apply (Transfer.exact_iff (quotientRow σ J)).mpr
  intro U x hx point hp
  change action (Cech.π σ J 1) U x = 0 at hx
  obtain ⟨V, i, hv, y, hy⟩ := (Cech.quotient_zero σ x).mp hx point hp
  refine ⟨V, i, hv, (upstairs σ (term J 0) V).symm y, ?_⟩
  change action (proj J 0) (pre f V) y = upstairs σ _ V (rst _ i x)
  exact hy

end DirectImage

end ComplexGeometry
