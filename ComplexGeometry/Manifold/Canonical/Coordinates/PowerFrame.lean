module

public import ComplexGeometry.Manifold.Canonical.Coordinates.ChartFrame
public import ComplexGeometry.Manifold.Canonical.Section.PowerModule
import ComplexGeometry.Manifold.Canonical.Section.PowerOperations

/-!
# Coordinates in a nowhere vanishing section

Multiplication by the frame identifies scalar functions with sections as
modules on the open. Changing the frame divides the coordinate by a unit.
-/

@[expose] public noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {m : ℤ}

theorem contMDiff_div_frame (t : canonicalPower E M m) (ht : ∀ x, t.val x ≠ 0)
    (s : canonicalPower E M m) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun x ↦ s.val x / t.val x) := by
  apply mem_canonicalPower_zero_iff.mp
  have h := mul_mem_canonicalPower s.property (inv_mem_canonicalPower t.property ht)
  simpa only [add_neg_cancel, Pi.mul_def, Pi.inv_def, div_eq_mul_inv] using h

/-- Multiplication by a frame with inverse given by division in the same degree. -/
def powerFrameEquiv (t : canonicalPower E M m) (ht : ∀ x, t.val x ≠ 0) :
    HolomorphicFunction E M ≃ₗ[HolomorphicFunction E M] canonicalPower E M m where
  toFun g := g • t
  invFun s := ⟨fun x ↦ s.val x / t.val x, contMDiff_div_frame t ht s⟩
  left_inv := by
    intro g
    ext x
    change (g x * t.val x) / t.val x = g x
    exact mul_div_cancel_right₀ _ (ht x)
  right_inv := by
    intro s
    apply Subtype.ext
    funext x
    change s.val x / t.val x * t.val x = s.val x
    exact div_mul_cancel₀ _ (ht x)
  map_add' := by
    intro a b
    apply Subtype.ext
    funext x
    change (a x + b x) * t.val x = a x * t.val x + b x * t.val x
    ring
  map_smul' := by
    intro a b
    apply Subtype.ext
    funext x
    change (a x * b x) * t.val x = a x * (b x * t.val x)
    ring

variable (t : canonicalPower E M m) (ht : ∀ x, t.val x ≠ 0)

@[simp]
theorem powerFrameEquiv_apply (f : HolomorphicFunction E M) :
    powerFrameEquiv t ht f = f • t := by
  rfl

@[simp]
theorem powerFrameEquiv_symm_apply (s : canonicalPower E M m) (x : M) :
    (powerFrameEquiv t ht).symm s x = s.val x / t.val x := by
  rfl

/-- The change of frame is a unit, with no assumption on connectedness. -/
theorem powerFrameEquiv_isUnit_iff (s : canonicalPower E M m) :
    IsUnit ((powerFrameEquiv t ht).symm s) ↔ ∀ x, s.val x ≠ 0 := by
  rw [isUnit_holomorphicFunction_iff]
  simp only [powerFrameEquiv_symm_apply, div_ne_zero_iff]
  exact forall_congr' (fun x ↦ and_iff_left (ht x))

theorem unit_smul_frame_ne_zero (ht : ∀ x, t.val x ≠ 0)
    (u : (HolomorphicFunction E M)ˣ) (x : M) : (u.val • t).val x ≠ 0 := by
  have hu : u.val x ≠ 0 := (isUnit_holomorphicFunction_iff u.val).mp u.isUnit x
  simpa only [canonicalPower_holomorphic_smul_apply] using mul_ne_zero hu (ht x)

theorem powerFrameEquiv_change (u : (HolomorphicFunction E M)ˣ) (s : canonicalPower E M m) :
    (powerFrameEquiv (u.val • t) (unit_smul_frame_ne_zero t ht u)).symm s =
      (u⁻¹).val * (powerFrameEquiv t ht).symm s := by
  ext x
  simp only [powerFrameEquiv_symm_apply, canonicalPower_holomorphic_smul_apply]
  have hu : u.val x ≠ 0 := (isUnit_holomorphicFunction_iff u.val).mp u.isUnit x
  have hinv : (u⁻¹).val x = (u.val x)⁻¹ := by
    have h := congrArg (fun f : HolomorphicFunction E M ↦ f x) u.inv_val
    change (u⁻¹).val x * u.val x = 1 at h
    apply mul_right_cancel₀ hu
    simpa only [inv_mul_cancel₀ hu] using h
  change s.val x / (u.val x * t.val x) = (u⁻¹).val x * (s.val x / t.val x)
  rw [hinv]
  field_simp

variable [FiniteDimensional ℂ E] {U V : Opens M}

/-- The coordinate in a frame restricts with the frame. -/
theorem powerFrameEquiv_restrict (h : U ≤ V) (e : canonicalPower E V m)
    (he : ∀ x, e.val x ≠ 0) (s : canonicalPower E V m) :
    (powerFrameEquiv (canonicalPowerRestrict h m e) (fun x ↦ he (Opens.inclusion h x))).symm
        (canonicalPowerRestrict h m s) =
      holomorphicRestrict h ((powerFrameEquiv e he).symm s) := by
  ext x
  rfl

/-- In the atlas frame the coordinate is the original fixed-chart coefficient. -/
theorem powerFrameEquiv_chart_symm_apply {p : M} (h : U ≤ chartOpen E p)
    (s : canonicalPower E M m) (x : U) :
    (powerFrameEquiv (chartPowerFrame h m) (chartPowerFrame_ne_zero h m)).symm
        (canonicalPowerToOpen U m s) x = powerCoeff E m s.val p x.val := by
  exact div_chartPowerFrame h s x

end ComplexGeometry
