module

public import ComplexGeometry.Sheaf.StructureResolution.StructureLiftValue

/-!
# Correcting local representatives with a common section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open HolomorphicOpen

namespace StructureResolution

variable {X : Type} [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {T : Opens X} {V W : Opens T} {x : T}

local notation "H" => HolomorphicOpen.functor E T

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

local notation "J" => middle E X
local notation "Q" => quotient E X

variable {L P : SheafOfModules.{0} (holomorphicStructureSheaf E T)}
  {b : L ⟶ P} {u : L ⟶ (HolomorphicOpen.functor E T).obj (middle E X)}
  {v : P ⟶ (HolomorphicOpen.functor E T).obj (quotient E X)}
  (hv : b ≫ v = u ≫ (HolomorphicOpen.functor E T).map (projection E X))
  {t : Sec P V} {w : Sec ((HolomorphicOpen.functor E T).obj (middle E X)) V}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
include hv in
theorem correctedLift_germ (i : W ≤ V) (hx : x ∈ W) (l : Sec L W)
    (hl : action b W l = rst P i t) :
    moduleStalkMap x.val (projection E X)
      (ambientGerm J hx (action u W l - rst ((H).obj J) i w)) =
        ambientGerm Q (i hx) (action v V t - action ((H).map (projection E X)) V w) := by
  have hu : action ((H).map (projection E X)) W (action u W l) =
      rst ((H).obj Q) i (action v V t) := by
    rw [Grauert.action_comp, ← hv, ← Grauert.action_comp, hl, action_res]
  rw [ambientGerm_map,map_sub,hu,action_res,map_sub,ambientGerm_res,ambientGerm_res,map_sub]

include hv in
/-- A local numerator gives a local lift of the prescribed quotient germ
after subtraction of the common correction. -/
theorem exists_correctedLift (i : W ≤ V) (hx : x ∈ W) (l : Sec L W)
    (hl : action b W l = rst P i t) {q : moduleStalk Q x.val}
    (hq : ambientGerm Q (i hx) (action v V t - action ((H).map (projection E X)) V w) = q) :
    ∃ z : ∀ y, moduleStalk J y, IsStalkSectionAt z x.val ∧
      moduleStalkMap x.val (projection E X) (z x.val) = q ∧
      ∀ᶠ y in 𝓝 x, liftValue w y + stalkEvaluationExtension (inclusion E X) y.val (z y.val) =
        liftValue (V := W) (action u W l) y := by
  let d := action u W l - rst ((H).obj J) i w
  have h : x.val ∈ up T W := ⟨x,hx,rfl⟩
  refine ⟨sectionFamily (middle E X) (U := up T W) d,
    isStalkSectionAt_sectionFamily _ h,?_,?_⟩
  · rw [← ambientGerm_eq_family hx d]
    exact (correctedLift_germ hv i hx l hl).trans hq
  · filter_upwards [W.isOpen.mem_nhds hx] with y hy
    change liftValue w y + liftValue (V := W) d y = _
    rw [liftValue_sub _ _ hy,liftValue_restrict i _ hy,add_sub_cancel]

end StructureResolution

end ComplexGeometry
