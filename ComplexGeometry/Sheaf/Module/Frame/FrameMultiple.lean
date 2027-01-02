module

import ComplexGeometry.Sheaf.Module.Frame.FrameUnit
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Multiples of a holomorphic frame
-/

public section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : Type} [TopologicalSpace B] [ChartedSpace E B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E B)}
  {U : Opens B} {s : onOpen N U}

theorem IsFrame.ne_zero (hs : IsFrame N s) (b : U) : s ≠ 0 := by
  intro hz
  have hc := hs.coeff_frame (le_refl U)
  rw [restrict_self] at hc
  have hz' : hs.coeff (le_refl U) s = 0 := by
    simpa only [map_zero] using congrArg (hs.coeff (le_refl U)) hz
  rw [hz'] at hc
  have hh := congrArg (fun f : HolomorphicFunction E U ↦ f b) hc
  exact zero_ne_one hh

theorem isFrame_nsmul_iff {n : ℕ} (hn : 0 < n) :
    IsFrame N (n • s) ↔ IsFrame N s := by
  let c : HolomorphicFunction E U := (n : HolomorphicFunction E U)
  have hu : IsUnit c := (isUnit_holomorphicFunction_iff c).2 (by
    intro b
    let ev : HolomorphicFunction E U →+* ℂ :=
      ⟨⟨⟨fun f ↦ f b, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩
    change ev c ≠ 0
    change ev (n : HolomorphicFunction E U) ≠ 0
    rw [map_natCast]
    exact_mod_cast hn.ne' )
  have he (t : onOpen N U) : c • t = n • t := by
    exact Nat.cast_smul_eq_nsmul _ _ _
  constructor
  · intro hs
    obtain ⟨u, hu⟩ := hu
    have hi : IsFrame N ((↑u⁻¹ : HolomorphicFunction E U) • (n • s)) :=
      hs.smul_unit u⁻¹.isUnit
    have hh : (↑u⁻¹ : HolomorphicFunction E U) • (n • s) = s := by
      rw [← he, ← hu, ← mul_smul]
      simp
    rwa [hh] at hi
  · intro hs
    simpa only [he] using hs.smul_unit hu

end HolomorphicModule

end ComplexGeometry
