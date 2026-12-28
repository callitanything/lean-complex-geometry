module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Complex.Liouville

/-!
# Every finite value occurs away from the lattice
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

open scoped Classical

private theorem inverse_analyticAt (P : PeriodPair) {c : ℂ} (h : ∀ z ∉ P.lattice,
    P.weierstrassP z ≠ c) (a : ℂ) :
    AnalyticAt ℂ (fun z ↦ if z ∈ P.lattice then 0 else (P.weierstrassP z - c)⁻¹) a := by
  by_cases ha : a ∈ P.lattice
  · let g := fun z ↦ (z - a) ^ 2 * (P.weierstrassPExcept a z - 1 / a ^ 2 - c) + 1
    have hg : AnalyticAt ℂ g a :=
      (((analyticAt_id.sub (analyticAt_const (v := a))).pow 2).mul
        (((P.analyticAt_weierstrassPExcept a).sub analyticAt_const).sub analyticAt_const)).add
          analyticAt_const
    refine (((analyticAt_id.sub (analyticAt_const (v := a))).pow 2).div hg
      (by simp [g])).congr ?_
    filter_upwards [P.compl_lattice_sdiff_singleton_mem_nhds a] with z hz
    change (z - a) ^ 2 / g z = _
    by_cases he : z = a
    · simp [he,ha]
    have hn : z ∉ P.lattice := fun hm ↦ hz ⟨hm,he⟩
    have ht : g z = (z - a) ^ 2 * (P.weierstrassP z - c) := by
      rw [← P.weierstrassPExcept_add ⟨a,ha⟩]
      dsimp [g]
      have hza := sub_ne_zero.mpr he
      simp only [mul_sub,mul_add,mul_one_div,div_self (pow_ne_zero 2 hza)]
      ring
    rw [ite_eq_right hn,ht,div_mul_eq_div_div,div_self (pow_ne_zero 2 (sub_ne_zero.mpr he)),one_div]
  · refine (((P.analyticOnNhd_weierstrassP a ha).sub analyticAt_const).inv
      (sub_ne_zero.mpr (h a ha))).congr ?_
    filter_upwards [P.isClosed_lattice.isOpen_compl.mem_nhds ha] with z hz
    exact (ite_eq_right (show z ∉ P.lattice from hz)).symm

/-- Otherwise the reciprocal of the shifted function would extend by
zero to an entire doubly periodic function. -/
theorem exists_weierstrassP_eq (P : PeriodPair) (c : ℂ) :
    ∃ a ∉ P.lattice, P.weierstrassP a = c := by
  by_contra! h
  let f := fun z ↦ if z ∈ P.lattice then 0 else (P.weierstrassP z - c)⁻¹
  have hd : Differentiable ℂ f := fun z ↦ (inverse_analyticAt P h z).differentiableAt
  have hper : ∀ z w : ℂ, w ∈ P.lattice → f (z + w) = f z := by
    intro z w hw
    unfold f
    rw [P.weierstrassP_add_coe z ⟨w,hw⟩,add_mem_cancel_right hw]
  have he := hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic P.lattice f hd.continuous hper).isBounded
    (P.ω₁ / 2) 0
  simp [f,P.ω₁_div_two_notMem_lattice,
    sub_ne_zero.mpr (h _ P.ω₁_div_two_notMem_lattice)] at he

end ComplexGeometry
