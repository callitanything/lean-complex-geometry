module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryRows
public import Oka.PointCohomology
public import Oka.Shift

/-!
# From local to global boundaries in degree one
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open scoped Topology

namespace ComplexGeometry

namespace DirectImage

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
  {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {f : TopCat.of X ⟶ TopCat.of Y}
  (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  {M : SheafOfModules.{0} R} (J : InjectiveResolution M)

/-- Vanishing of the first cohomology of the ordinary direct image lets one
lift a global boundary through the pushed injective sheaf. -/
theorem toBoundaries_surjective (h₁ : Subsingleton ((under (push σ M)).H 1)) :
    Function.Surjective (action (toBoundaries σ J) ⊤) := by
  have he := under_exact (firstRow_shortExact σ J)
  exact lift_of_vanish he h₁

theorem boundary_of_pointClass_eq_zero (h₁ : Subsingleton ((under (push σ M)).H 1))
    {x : Sec (syz J 1) ⊤} (hx : pointClass σ J 1 x = 0) :
    Cech.Boundary J 1 x := by
  let y : Sec (push σ (syz J 1)) ⊤ := (topSec σ (syz J 1)).symm x
  have hy : action (Cech.π σ J 1) ⊤ y = 0 := hx
  have he := under_exact (secondRow_shortExact σ J)
  obtain ⟨t, ht⟩ := TopCat.Sheaf.sections_exact_of_left_exact he.exact he.mono_f y hy
  obtain ⟨w, hw⟩ := toBoundaries_surjective σ J h₁ t
  have hh : action (kernel.ι (Cech.π σ J 1)) ⊤ (action (toBoundaries σ J) ⊤ w) = y := by
    rw [hw]
    exact ht
  rw [action_comp, kernel.lift_ι] at hh
  exact ⟨upstairs σ (term J 0) ⊤ w, hh⟩

end DirectImage

end ComplexGeometry
