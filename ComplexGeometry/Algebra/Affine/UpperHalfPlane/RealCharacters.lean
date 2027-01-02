module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Module.Hom
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Topology.MetricSpace.Bounded
public import ComplexGeometry.Algebra.Character.CharacterRank

/-!
# Pulling back real characters
-/

@[expose] public noncomputable section

open Function Module

namespace ComplexGeometry

variable {G H : Type*} [Group G] [Group H]

/-- The real vector space of homomorphisms to the additive group of the reals. -/
abbrev RealCharacters (G : Type*) [Group G] := Additive G →+ ℝ

/-- Restriction of a character along a group homomorphism. -/
def characterPullback (f : G →* H) : RealCharacters H →ₗ[ℝ] RealCharacters G where
  toFun χ := χ.comp (MonoidHom.toAdditive f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem characterPullback_injective_of_surjective (f : G →* H) (hf : Surjective f) :
    Injective (characterPullback f) := by
  intro χ ψ he
  ext y
  obtain ⟨x, hx⟩ := hf y
  have hh := congrArg (fun c : RealCharacters G ↦ c (Additive.ofMul x)) he
  simpa [characterPullback, hx] using hh

theorem characterPullback_bijective_of_isAbelianization {f : G →* H}
    (h : Group.IsAbelianization f) : Bijective (characterPullback f) := by
  refine ⟨characterPullback_injective_of_surjective f h.surjective, ?_⟩
  intro χ
  let ψ : H →* Multiplicative ℝ := h.lift (AddMonoidHom.toMultiplicative χ)
  refine ⟨MonoidHom.toAdditive ψ, ?_⟩
  ext x
  exact h.lift_apply_apply (AddMonoidHom.toMultiplicative χ) x

theorem characterPullback_injective_of_finiteIndex (f : G →* H)
    (h : f.range.FiniteIndex) : Injective (characterPullback f) := by
  intro χ ψ he
  ext y
  let : f.range.FiniteIndex := h
  obtain ⟨n, hn, _, hpow⟩ := f.range.exists_pow_mem_of_index_ne_zero
    Subgroup.FiniteIndex.index_ne_zero y
  obtain ⟨x, hx⟩ := hpow
  have hh := congrArg (fun c : RealCharacters G ↦ c (Additive.ofMul x)) he
  have hp : χ (Additive.ofMul (y ^ n)) = ψ (Additive.ofMul (y ^ n)) := by
    simpa [characterPullback, hx] using hh
  have hnsmul : n • χ (Additive.ofMul y) = n • ψ (Additive.ofMul y) := by
    simpa using hp
  exact (nsmul_right_injective (Nat.ne_of_gt hn)) hnsmul

theorem characterPullback_bijective_of_finite_kernel (f : G →* H)
    (hs : Surjective f) (hf : Finite f.ker) : Bijective (characterPullback f) := by
  refine ⟨characterPullback_injective_of_surjective f hs, ?_⟩
  intro χ
  let : Finite f.ker := hf
  have hker : f.ker ≤ (AddMonoidHom.toMultiplicative χ).ker := by
    intro x hx
    have hpow : x ^ Nat.card f.ker = 1 := by
      have he : (⟨x, hx⟩ : f.ker) ^ Nat.card f.ker = 1 := pow_card_eq_one'
      exact congrArg Subtype.val he
    have hh := congrArg (fun y : G ↦ χ (Additive.ofMul y)) hpow
    have hn : Nat.card f.ker • χ (Additive.ofMul x) = 0 := by simpa using hh
    have hχ : χ (Additive.ofMul x) = 0 :=
      (nsmul_eq_zero_iff.mp hn).resolve_right Nat.card_pos.ne'
    exact hχ
  let ψ : H →* Multiplicative ℝ := f.liftOfSurjective hs ⟨AddMonoidHom.toMultiplicative χ, hker⟩
  refine ⟨MonoidHom.toAdditive ψ, ?_⟩
  ext x
  have he := (f.liftOfSurjective hs).symm_apply_apply ⟨AddMonoidHom.toMultiplicative χ, hker⟩
  exact congrArg (fun g : {g : G →* Multiplicative ℝ // f.ker ≤ g.ker} ↦ g.val x) he

end ComplexGeometry
