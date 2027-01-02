module

public import ComplexGeometry.Algebra.AlternatingForm.SurfaceVector
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Surface.Intersection.Twisted.Complement

/-!
# Linear equivalences for a nonzero determinant or scalar
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable (e : E ≃ₗ[ℂ] ℂ × ℂ)

def linearPair (v w : E) : (ℂ × ℂ) →ₗ[ℂ] E where
  toFun z := z.1 • v + z.2 • w
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' a b := by simp [smul_add,smul_smul]

omit [FiniteDimensional ℂ E] in
theorem linearPair_injective {v w : E} (h : surfaceArea e v w ≠ 0) :
    Injective (linearPair v w) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro z hz
  change z.1 • v + z.2 • w = 0 at hz
  have hww : surfaceArea e v v = 0 := by simp [surfaceArea_apply, mul_comm]
  have hw := congrArg (surfaceArea e v) hz
  rw [map_add, map_smul, map_smul, map_zero, hww, smul_zero, zero_add, smul_eq_mul] at hw
  have h₂ := (mul_eq_zero.mp hw).resolve_right h
  rw [h₂, zero_smul, add_zero] at hz
  have h₁ := (smul_eq_zero.mp hz).resolve_right (show v ≠ 0 from by
    rintro rfl; simp [surfaceArea_apply] at h)
  exact Prod.ext h₁ h₂

/-- The values on the degenerate locus are immaterial to the excision argument. -/
theorem exists_pair_map (v w : E) :
    ∃ g : (ℂ × ℂ) ≃L[ℂ] E, surfaceArea e v w ≠ 0 → ∀ z,
      g z = z.1 • v + z.2 • w := by
  by_cases h : surfaceArea e v w ≠ 0
  · have hb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      e.finrank_eq.symm).mp (linearPair_injective e h)
    exact ⟨(LinearEquiv.ofBijective _ ⟨linearPair_injective e h,hb⟩).toContinuousLinearEquiv,
      fun _ _ ↦ rfl⟩
  · exact ⟨e.symm.toContinuousLinearEquiv,fun h' ↦ False.elim (h h')⟩

omit [FiniteDimensional ℂ E] in
theorem exists_scalar_map (a : ℂ) :
    ∃ g : E ≃L[ℂ] E, a ≠ 0 → ∀ z, g z = a • z := by
  by_cases ha : a ≠ 0
  · let f : E ≃L[ℂ] E :=
      { toFun := fun v ↦ a • v
        invFun := fun v ↦ a⁻¹ • v
        left_inv := fun v ↦ inv_smul_smul₀ ha v
        right_inv := fun v ↦ smul_inv_smul₀ ha v
        map_add' := fun v w ↦ smul_add a v w
        map_smul' := fun b v ↦ smul_comm a b v
        continuous_toFun := continuous_const.smul continuous_id
        continuous_invFun := continuous_const.smul continuous_id }
    exact ⟨f,fun _ _ ↦ rfl⟩
  · exact ⟨ContinuousLinearEquiv.refl ℂ E,fun h ↦ False.elim (ha h)⟩

end ComplexGeometry.SurfaceIndex
