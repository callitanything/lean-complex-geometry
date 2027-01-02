module

public import ComplexGeometry.Sheaf.Support.PointSupport
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Cancellation of a function that can vanish only at one point
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V : Opens X} {x : X}

theorem HasNoPointSections.eq_zero_of_smul_eq_zero [T1Space X]
    (h : HasNoPointSections N) (b : U)
    (t : HolomorphicFunction E U) (ht : ∀ y, t y = 0 → y = b)
    (s : onOpen N U) (hs : t • s = 0) : s = 0 := by
  apply h.eq_zero b.property s
  intro V e hb
  have hu : IsUnit (holomorphicRestrict (E := E) e t) := by
    rw [isUnit_holomorphicFunction_iff]
    intro y hy
    have heq := ht (Opens.inclusion e y) (by simpa only [holomorphicRestrict_apply] using hy)
    have : y.val = b.val := congrArg Subtype.val heq
    exact hb (this ▸ y.property)
  apply hu.smul_eq_zero.mp
  have hr := congrArg (restrict N e) hs
  rw [(restrict N e).map_smulₛₗ] at hr
  simpa only [map_zero] using hr

theorem HasNoPointSections.injective_smul [T1Space X]
    (h : HasNoPointSections N) (b : U)
    (t : HolomorphicFunction E U) (ht : ∀ y, t y = 0 → y = b) :
    Function.Injective (fun s : onOpen N U ↦ t • s) := by
  intro s u hsu
  apply sub_eq_zero.mp
  apply h.eq_zero_of_smul_eq_zero b t ht
  change t • s = t • u at hsu
  rw [smul_sub, hsu, sub_self]

end HolomorphicModule

end ComplexGeometry
