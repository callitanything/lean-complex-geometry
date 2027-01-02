module

public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic
public import ComplexGeometry.Topology.Winding.Order
public import ComplexGeometry.Topology.Winding.Period
import ComplexGeometry.Topology.Winding.Exponential

/-!
# The counterclockwise class of a punctured disk

The fixed generator used by the extension theorem winds once. The
winding functional therefore compares its image with any smaller
counterclockwise circle without identifying base points.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace UpperDisc

open Singular unitInterval

/-- The inclusion of the punctured unit disk in the complex plane. -/
abbrev coordinate : C(disc, ℂ) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- The winding functional of the inclusion. -/
def windingPeriods : FirstHomology disc →ₗ[ℤ] ℤ :=
  Winding.periods coordinate (fun z ↦ z.property.1)

theorem windingPeriods_generator :
    windingPeriods (hurewicz (proj start) generator).toAdd = 1 := by
  change Winding.periods coordinate _ (hurewicz (proj start) (.of (.mk turn))).toAdd = 1
  rw [Winding.periods_hurewicz]
  apply (Int.cast_injective : Function.Injective (fun n : ℤ ↦ (n : ℂ)))
  have hc : Continuous (fun t : I ↦ Complex.I + (t.val : ℂ)) :=
    continuous_const.add (Complex.continuous_ofReal.comp continuous_subtypeVal)
  have he : ∀ t : I, (ANNS.LineClass.Exp (Complex.I + (t.val : ℂ))).val = (coordinate ∘ turn) t := by
    intro t
    rfl
  have hend : (coordinate ∘ turn) 1 = (coordinate ∘ turn) 0 :=
    congrArg coordinate (turn.target.trans turn.source.symm)
  rw [Winding.cast_turn hc he, hend]
  norm_num

variable {r : ℝ} (hr : 0 < r) (hu : r < 1)

/-- The standard circle of a specified radius in the punctured unit disk. -/
def circleAt {r : ℝ} (hr : 0 < r) (hu : r < 1) : C(Circle, disc) :=
  ⟨fun z ↦ ⟨Winding.roundMap 0 r z, by
    have hd := Winding.dist_roundMap 0 hr z
    have hn : ‖Winding.roundMap 0 r z‖ = r := by simpa [dist_eq_norm] using hd
    constructor
    · intro hz
      rw [hz, norm_zero] at hn
      exact (ne_of_gt hr) hn.symm
    · simpa [hn] using hu
  ⟩, by
    exact (Winding.roundMap 0 r).continuous.subtype_mk _
  ⟩

theorem windingPeriods_circleAt (p : Path (1 : Circle) 1)
    (hp : ∀ t, p t = Circle.exp (2 * Real.pi * t)) :
    windingPeriods (FirstHomology.map (circleAt hr hu) (hurewicz 1 (.of (.mk p))).toAdd) = 1 := by
  change Winding.periods coordinate _ (FirstHomology.map (circleAt hr hu)
    (hurewicz 1 (.of (.mk p))).toAdd) = 1
  rw [Winding.periods_map, Winding.periods_hurewicz]
  have hfun : ((coordinate.comp (circleAt hr hu)) ∘ p) =
      (fun t : I ↦ (r : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ)) := by
    funext t
    change Winding.roundMap 0 r (p t) = _
    rw [hp t]
    simp [Winding.roundMap]
  rw [hfun]
  have hc : Continuous (fun t : I ↦ (Circle.exp (2 * Real.pi * t) : ℂ)) := by
    have he : (fun t : I ↦ (Circle.exp (2 * Real.pi * t) : ℂ)) = fun t ↦ (p t : ℂ) := by
      funext t
      rw [hp t]
    rw [he]
    exact continuous_subtypeVal.comp p.continuous
  rw [Winding.turn_pos_mul hc (fun _ ↦ Circle.coe_ne_zero _) continuous_const (fun _ ↦ hr)]
  exact Winding.turn_expLoop

theorem map_circleAt (p : Path (1 : Circle) 1)
    (hp : ∀ t, p t = Circle.exp (2 * Real.pi * t)) :
    FirstHomology.map (circleAt hr hu) (hurewicz 1 (.of (.mk p))).toAdd =
      (hurewicz (proj start) generator).toAdd := by
  let α : FundamentalGroup Circle 1 := .of (.mk p)
  obtain ⟨n, hn⟩ := exists_zsmul_meridian (ContinuousMap.id disc) ((circleAt hr hu) 1)
    (FundamentalGroup.map (circleAt hr hu) 1 α)
  have hidmap (y : disc) (v : FundamentalGroup disc y) :
      (hurewicz ((ContinuousMap.id disc) y) (FundamentalGroup.map (ContinuousMap.id disc) y v)).toAdd =
        (hurewicz y v).toAdd := by
    exact (hurewicz_map y (ContinuousMap.id disc) v).symm.trans (FirstHomology.map_id _)
  have hid : (hurewicz ((circleAt hr hu) 1)
      (FundamentalGroup.map (circleAt hr hu) 1 α)).toAdd =
        n • (hurewicz (proj start) generator).toAdd := by
    simpa only [meridian, hidmap] using hn
  have hh := (hurewicz_map 1 (circleAt hr hu) α).trans hid
  have hv := congrArg windingPeriods hh
  have hv' := windingPeriods_circleAt hr hu p hp
  rw [hv', map_zsmul, windingPeriods_generator, zsmul_eq_mul, mul_one] at hv
  have hn1 : n = 1 := hv.symm
  simpa [hn1, α] using hh

theorem meridian_eq_map_circleAt {X : Type} [TopologicalSpace X] (j : C(disc, X))
    (p : Path (1 : Circle) 1) (hp : ∀ t, p t = Circle.exp (2 * Real.pi * t)) :
    meridian j =
      FirstHomology.map (j.comp (circleAt hr hu)) (hurewicz 1 (.of (.mk p))).toAdd := by
  rw [FirstHomology.map_comp, map_circleAt hr hu p hp]
  change (hurewicz (j (proj start)) (FundamentalGroup.map j (proj start) generator)).toAdd = _
  exact (hurewicz_map (proj start) j generator).symm

end UpperDisc

end ComplexGeometry
