module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstBoundaryQuotient

/-!
# The two short exact sequences for the degree-one edge map
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Resolution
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

/-- The boundaries form the kernel of the local cohomology class map. -/
abbrev boundaries := kernel (Cech.π σ J 1)

abbrev toBoundaries : push σ (term J 0) ⟶ boundaries σ J :=
  kernel.lift _ ((direct σ).map (proj J 0)) (proj_classProjection σ J)

theorem inc_toBoundaries :
    (direct σ).map (inc J 0) ≫ toBoundaries σ J = 0 := by
  apply (cancel_mono (kernel.ι (Cech.π σ J 1))).1
  simp only [Category.assoc, toBoundaries, kernel.lift_ι, zero_comp, ← Functor.map_comp]
  have hz : inc J 0 ≫ proj J 0 = 0 := (row J 0).zero
  rw [hz, Functor.map_zero]

def firstRow : ShortComplex (SheafOfModules.{0} S) :=
  ShortComplex.mk _ _ (inc_toBoundaries σ J)

def secondRow : ShortComplex (SheafOfModules.{0} S) :=
  ShortComplex.mk _ _ (kernel.condition (Cech.π σ J 1))

theorem firstRow_shortExact : (firstRow σ J).ShortExact := by
  have hm : Mono ((direct σ).map (inc J 0)) := by
    constructor
    intro W a b e
    ext U x
    apply Cech.inj (inc_mono J 0) (pre f U.unop)
    exact congrArg (fun k ↦ action k U.unop x) e
  have he : Epi (toBoundaries σ J) := by
    exact (ShortComplex.exact_iff_epi_kernel_lift (quotientRow σ J)).mp
      (quotientRow_exact σ J)
  refine ShortComplex.ShortExact.mk' ?_ hm he
  apply (Transfer.exact_iff (firstRow σ J)).mpr
  intro U x hx point hp
  have hx' : action (proj J 0) (pre f U) (upstairs σ (term J 0) U x) = 0 := by
    change action (toBoundaries σ J) U x = 0 at hx
    change action ((direct σ).map (proj J 0)) U x = 0
    rw [← kernel.lift_ι (Cech.π σ J 1) ((direct σ).map (proj J 0))
      (proj_classProjection σ J), ← action_comp, hx, map_zero]
  obtain ⟨y, hy⟩ := Cech.inc_lift J 0 _ hx'
  refine ⟨U, le_rfl, hp, (upstairs σ (syz J 0) U).symm y, ?_⟩
  change action (inc J 0) (pre f U) y = upstairs σ (term J 0) U (rst _ le_rfl x)
  rw [rst_id]
  exact hy

theorem secondRow_shortExact : (secondRow σ J).ShortExact := by
  have hm : Mono (kernel.ι (Cech.π σ J 1)) := inferInstance
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel (Cech.π σ J 1))
    hm (classProjection_epi σ J)

end DirectImage

end ComplexGeometry
