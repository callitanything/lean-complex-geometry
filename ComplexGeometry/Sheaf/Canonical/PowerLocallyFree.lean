module

public import ComplexGeometry.Manifold.Canonical.Coordinates.PowerFrame
import ComplexGeometry.Sheaf.Module.Rank.LocalUnit
public import ComplexGeometry.Sheaf.Canonical.PowerModule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-!
# Integral canonical powers are locally free of rank one

A local frame gives an isomorphism with the unit on the entire over-category.
The chart frames provide such a cover, including in negative degrees.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {U V : Opens M} {m : ℤ}

/-- Multiplication by a frame on `U` trivializes the module on every smaller open. -/
def canonicalPowerOverIso (t : canonicalPower E U m) (ht : ∀ x, t.val x ≠ 0) :
    SheafOfModules.unit ((holomorphicStructureSheaf E M).over U) ≅
      (canonicalPowerModule E M m).over U :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W ↦ (powerFrameEquiv (canonicalPowerRestrict (unop W).hom.le m t)
        (fun x ↦ ht (Opens.inclusion (unop W).hom.le x))).toModuleIso) (by
          intro W Z i
          ext
          rfl
        ))

theorem canonicalPowerOverIso_hom_app (t : canonicalPower E U m) (ht : ∀ x, t.val x ≠ 0)
    (h : V ≤ U) (g : HolomorphicFunction E V) :
    (canonicalPowerOverIso t ht).hom.val.app (op (Over.mk (homOfLE h))) g =
      g • canonicalPowerRestrict h m t := by
  change (((SheafOfModules.forget _).map (canonicalPowerOverIso t ht).hom).app
    (op (Over.mk (homOfLE h)))) g = _
  simp only [canonicalPowerOverIso, Functor.preimageIso_hom, Functor.map_preimage]
  rfl

theorem canonicalPowerOverIso_inv_app (t : canonicalPower E U m) (ht : ∀ x, t.val x ≠ 0)
    (h : V ≤ U) (s : canonicalPower E V m) (x : V) :
    (show HolomorphicFunction E V from
      (canonicalPowerOverIso t ht).inv.val.app (op (Over.mk (homOfLE h))) s) x =
        s.val x / t.val (Opens.inclusion h x) := by
  change (show HolomorphicFunction E V from
    (((SheafOfModules.forget _).map (canonicalPowerOverIso t ht).inv).app
      (op (Over.mk (homOfLE h))) s)) x = _
  simp only [canonicalPowerOverIso, Functor.preimageIso_inv, Functor.map_preimage]
  rfl

variable (E M)

/-- A distinguished trivialization of each power over every preferred chart. -/
def canonicalPowerChartIso (m : ℤ) (p : M) :
    SheafOfModules.unit ((holomorphicStructureSheaf E M).over (chartOpen E p)) ≅
      (canonicalPowerModule E M m).over (chartOpen E p) :=
  canonicalPowerOverIso (chartPowerFrame le_rfl m) (chartPowerFrame_ne_zero le_rfl m)

instance canonicalPowerModuleIsLocallyFree (m : ℤ) :
    (canonicalPowerModule E M m).IsLocallyFree := by
  exact isLocallyFree_of_localUnitIso (iSup_chartOpen E) (canonicalPowerChartIso E M m)

instance canonicalPowerModuleIsFiniteType (m : ℤ) :
    (canonicalPowerModule E M m).IsFiniteType := by
  exact isFiniteType_of_localUnitIso (iSup_chartOpen E) (canonicalPowerChartIso E M m)

end ComplexGeometry
