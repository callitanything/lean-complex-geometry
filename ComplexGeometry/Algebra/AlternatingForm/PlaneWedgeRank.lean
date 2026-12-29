module

public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank detected by the wedge of two covectors
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

open Module

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (k : Basis (Fin 2) ℂ E)
  {p q : E →ₗ[ℂ] ℂ}

/-- A nonzero second covector detects the common tangent line. -/
theorem eq_zero_of_planeWedge_eq_zero (h : planeWedge k p q = 0) (hq : q ≠ 0)
    {v : E} (hv : q v = 0) : p v = 0 := by
  by_contra hn
  apply hq
  apply LinearMap.ext
  intro w
  have he := (planeWedge_eq_zero_iff k p q).mp h v w
  rw [hv,mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hn

theorem planeWedge_ne_zero_iff [FiniteDimensional ℂ E] :
    planeWedge k p q ≠ 0 ↔ Injective (p.prod q) := by
  constructor
  · intro hn
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    obtain ⟨w,hw⟩ := planeArea_exists_ne_zero k h
    apply mul_ne_zero hn hw
    have hf : p v = 0 := congrArg Prod.fst hv
    have hg : q v = 0 := congrArg Prod.snd hv
    rw [← planeWedge_apply,hf,hg,zero_mul,mul_zero,sub_zero]
  intro hi hz
  have hd : finrank ℂ E = 2 := by rw [finrank_eq_card_basis k,Fintype.card_fin]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod,hd])).mp hi
  obtain ⟨v,hv⟩ := hs (1,0)
  obtain ⟨w,hw⟩ := hs (0,1)
  have h := (planeWedge_eq_zero_iff k p q).mp hz v w
  have h₁ : p v = 1 := congrArg Prod.fst hv
  have h₂ : q w = 1 := congrArg Prod.snd hw
  have h₃ : q v = 0 := congrArg Prod.snd hv
  rw [h₁,h₂,h₃,mul_zero,mul_one] at h
  exact one_ne_zero h

end ComplexGeometry
