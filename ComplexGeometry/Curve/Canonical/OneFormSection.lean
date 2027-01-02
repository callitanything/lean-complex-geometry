module

public import ComplexGeometry.Curve.Canonical.DualCurveFrame
public import ComplexGeometry.Curve.Map.Genus
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Coordinates
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
import ComplexGeometry.Manifold.Canonical.Section.PowerLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Holomorphic covectors as canonical sections on a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]

/-- Evaluate a covector at one in each preferred chart of a curve. -/
def curveSection (C : Type) [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C] :
    holomorphicOneForms ℂ C →ₗ[ℂ] canonicalPower ℂ C 1 where
  toFun α := ⟨fun x ↦ α.val x 1,by
    apply mem_canonicalPower_iff_at_self.mpr
    intro x
    apply (contMDiffAt_apply α (mem_chart_source ℂ x) 1).congr_of_eventuallyEq
    filter_upwards with y
    change transition ℂ y x y ^ (1 : ℤ) * α.val y 1 =
      α.val y (tangentCoordChange 𝓘(ℂ) x y y 1)
    rw [zpow_one,curve_tangentCoordChange_apply,mul_one]
    exact (show α.val y (transition ℂ y x y) = transition ℂ y x y * α.val y 1 by
      simpa using (α.val y).map_smul (transition ℂ y x y) (1 : ℂ)).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem injective_curveSection : Injective (curveSection C) := by
  intro α β h
  apply Subtype.ext
  funext x
  apply ContinuousLinearMap.ext
  intro z
  have he : α.val x 1 = β.val x 1 := congrFun (congrArg Subtype.val h) x
  simpa using ((α.val x).map_smul z (1 : ℂ)).trans
    ((congrArg (z • ·) he).trans ((β.val x).map_smul z (1 : ℂ)).symm)

theorem card_le_curveGenus [CompactSpace C] [T2Space C] [ConnectedSpace C]
    {J : Type} [Fintype J] {α : J → holomorphicOneForms ℂ C} (hi : LinearIndependent ℂ α) :
    Fintype.card J ≤ curveGenus C := by
  rw [← plurigenus_one_eq_curveGenus,plurigenus,Nat.cast_one]
  let := finiteDimensional_canonicalPower ℂ C 1
  exact (hi.map' (curveSection C)
    (LinearMap.ker_eq_bot.mpr injective_curveSection)).fintype_card_le_finrank

end ComplexGeometry.holomorphicOneForms
