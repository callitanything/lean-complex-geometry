module

import ComplexGeometry.Surface.Kodaira.Map.LiftBase
public import ComplexGeometry.Algebra.Affine.FiberMap
import ComplexGeometry.Analysis.Lattice.Affine.AffineIncrements
import ComplexGeometry.Analysis.PlaneCurve.VerticalSlope

/-!
# Rigidity of entire maps respecting Kodaira periods
-/

public section

namespace ComplexGeometry.KodairaData.RespectsPowers

variable {d e : KodairaData} {n : ℕ} {f : ℂ × ℂ → ℂ × ℂ}
  (h : d.RespectsPowers e n f) (hd : d.c ≠ 0) (hn : 0 < n) (hf : Differentiable ℂ f)

include h hd hn hf in
theorem affine : ∃ A : AffineFiberMap, f = A.apply ∧ A.r * d.c = e.c * star A.a * A.a := by
  obtain ⟨a, ha⟩ := h.affine_base hd hn hf
  have hu (g : d.Shift) (k : e.Shift) (hk : ∀ x, f (g ^ n • x) = k • f x) :
      (k.u : ℂ) = a * ((g ^ n).u : ℂ) := by
    have he := congrArg Prod.fst (hk 0)
    rw [ha, smul_apply, smul_apply] at he
    simp only [Prod.fst_zero, zero_add] at he
    linear_combination -he
  have hv (v : ℂ) (hv : v ∈ d.fiber) (z w : ℂ) :
      (f (z, w + n • v)).2 - (f (z, w)).2 ∈ e.fiber := by
    obtain ⟨k, hk⟩ := h (d.vertical ⟨v, hv⟩)
    have h0 : k.u = 0 := Subtype.ext (by rw [hu _ _ hk, pow_u]; simp [vertical])
    have he := hk (z, w)
    rw [pow_vertical_smul, smul_apply, h0] at he
    have hm := k.mem
    rw [h0] at hm
    rw [he]
    simpa using (e.fiber.sub_mem_iff_left e.q_zero).mp hm
  obtain ⟨r, hr, _⟩ := exists_vertical_slope d.fiber e.fiber hf.snd hn hv
  let p := fun z : ℂ ↦ (f (z, 0)).2
  have hp : Differentiable ℂ p :=
    hf.snd.comp (differentiable_id.prodMk (differentiable_const _))
  let c := e.c * star a * a - r * d.c
  have hi (u : ℂ) (hu' : u ∈ d.base) :
      ∃ b : ℂ, ∀ z : ℂ, p (z + n • u) = p z + (c * star (n • u) * z + b) := by
    let g := d.lift ⟨u, hu'⟩
    obtain ⟨k, hk⟩ := h g
    refine ⟨e.c * star (k.u : ℂ) * (f 0).1 + k.v - r * (g ^ n).v, fun z ↦ ?_⟩
    have hh := congrArg Prod.snd (hk (z, 0))
    have hx : ((g ^ n).u : ℂ) = n • u := pow_lift_u _ _
    simp only [smul_apply, hx, zero_add] at hh
    rw [hr, ha (z, 0)] at hh
    simp only [hu _ _ hk, hx, star_mul] at hh ⊢
    unfold p c
    linear_combination hh
  obtain ⟨hc, s, hs⟩ := affine_of_conjugate_increments d.base hp hn c hi
  refine ⟨⟨a, (f 0).1, r, s, (f 0).2⟩, funext fun x ↦ Prod.ext (ha x) ?_,
    (sub_eq_zero.mp hc).symm⟩
  rw [hr x.1 x.2]
  exact congrArg (r * x.2 + ·) (hs x.1)

theorem mapsPeriods {A : AffineFiberMap} (h : d.RespectsPowers e 1 A.apply)
    (hc : A.r * d.c = e.c * star A.a * A.a) : A.MapsPeriods d e := by
  refine ⟨hc, fun g ↦ ?_⟩
  obtain ⟨k, hk⟩ := h g
  have he := hk 0
  simp only [pow_one, smul_apply, AffineFiberMap.apply, Prod.fst_zero, Prod.snd_zero, mul_zero,
    zero_add, Prod.mk.injEq] at he
  refine ⟨k, ?_, ?_⟩
  · linear_combination -he.1
  · linear_combination -he.2

end ComplexGeometry.KodairaData.RespectsPowers
