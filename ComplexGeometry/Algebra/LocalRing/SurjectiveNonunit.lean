module

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama

/-!
# A finite module divisible by a nonunit of a local ring
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

theorem subsingleton_of_surjective_smul_nonunit {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {a : R} (ha : ¬ IsUnit a)
    (hs : Surjective (fun v : M ↦ a • v)) : Subsingleton M := by
  have h : (⊤ : Submodule R M) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) := by
    intro v _
    obtain ⟨w,rfl⟩ := hs v
    exact Submodule.smul_mem_smul (show a ∈ IsLocalRing.maximalIdeal R from ha)
      (Submodule.mem_top : w ∈ (⊤ : Submodule R M))
  have e := Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ Module.Finite.fg_top h
    (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
  exact (subsingleton_iff_forall_eq 0).mpr fun v ↦ by
    have hv : v ∈ (⊤ : Submodule R M) := Submodule.mem_top
    rwa [e, Submodule.mem_bot] at hv

end ComplexGeometry
