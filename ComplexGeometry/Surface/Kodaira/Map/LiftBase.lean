module

public import ComplexGeometry.Surface.Kodaira.Group.Powers
public import ComplexGeometry.Analysis.PlaneCurve.VerticalSlope
public import ComplexGeometry.Analysis.Lattice.Affine.AffineIncrements

/-!
# The base coordinate of a holomorphic lift from a primary Kodaira surface

A possible vertical linear term in the first component contributes an
antiholomorphic coefficient to the increments on the base. The two
orders of translation give the same value, so this term vanishes.
-/

public section

namespace ComplexGeometry.KodairaData.RespectsPowers

variable {d e : KodairaData} {n : ℕ} {f : ℂ × ℂ → ℂ × ℂ}
  (h : d.RespectsPowers e n f) (hd : d.c ≠ 0) (hn : 0 < n) (hf : Differentiable ℂ f)

include h hd hn hf in
theorem affine_base :
    ∃ a : ℂ, ∀ x, (f x).1 = a * x.1 + (f 0).1 := by
  have hv (v : ℂ) (hv : v ∈ d.fiber) (z w : ℂ) :
      (f (z, w + n • v)).1 - (f (z, w)).1 ∈ e.base := by
    obtain ⟨k, hk⟩ := h (d.vertical ⟨v, hv⟩)
    have he := hk (z, w)
    rw [pow_vertical_smul, smul_apply] at he
    rw [he, add_sub_cancel_left]
    exact k.u.property
  obtain ⟨r, hr, _⟩ := exists_vertical_slope d.fiber e.base hf.fst hn hv
  let p := fun z : ℂ ↦ (f (z, 0)).1
  have hp : Differentiable ℂ p :=
    hf.fst.comp (differentiable_id.prodMk (differentiable_const _))
  have hi (u : ℂ) (hu : u ∈ d.base) :
      ∃ b : ℂ, ∀ z : ℂ, p (z + n • u) = p z + (-r * d.c * star (n • u) * z + b) := by
    let g := d.lift ⟨u, hu⟩
    obtain ⟨k, hk⟩ := h g
    refine ⟨k.u - r * (g ^ n).v, fun z ↦ ?_⟩
    have hh := congrArg Prod.fst (hk (z, 0))
    have hu' : ((g ^ n).u : ℂ) = n • u := pow_lift_u _ _
    simp only [smul_apply, hu', zero_add] at hh
    rw [hr] at hh
    unfold p
    linear_combination hh
  obtain ⟨hc, a, ha⟩ := affine_of_conjugate_increments d.base hp hn (-r * d.c) hi
  have hr0 := neg_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hd)
  refine ⟨a, fun x ↦ ?_⟩
  rw [hr x.1 x.2, hr0, zero_mul, zero_add]
  exact ha _

end ComplexGeometry.KodairaData.RespectsPowers
