/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Contour/Cycle/Winding.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Analysis.Contour.Cycle.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
public import TauCeti.Analysis.Contour.Winding.LocallyConstant
public import TauCeti.Analysis.Contour.Winding.Vanishing

/-!
# Winding numbers and trace-zero weights of contour cycles

The generalized winding number of a contour cycle takes a value at every point, by additive
extension from its closed absolutely continuous generators. Away from the cycle's trace, every
generator is in the classical regime: its principal value is an ordinary integral and its winding
number is an integer. On the trace the principal value need not exist, even for a Lipschitz
generator, and the value is then a junk value.
This file transfers that classical package to finite formal `ℤ`-combinations of curves.

The support formula is the bridge between the free-abelian-group definition and the single-curve
theory. It gives the ordinary contour-integral formula and integer-valuedness off the trace. It also
shows that the cycle winding number is locally constant on the trace complement, vanishes far from
the cycle, and hence vanishes on every unbounded connected component of the complement.

## Main results

* `TauCeti.Contour.Cycle.windingWeight` is the real index set to zero on the trace;
  `hasCompactSupport_windingWeight`, `windingWeight_sub_ae`, `indicator_windingWeight_eq_self`, and
  `tsupport_windingWeight_subset` characterize its support, additivity a.e., and restriction to a
  null-homology domain.
* `TauCeti.Contour.Cycle.windingNumber_eq_integral_of_not_mem_trace` identifies the winding number
  off the trace with the normalized ordinary cycle integral of the Cauchy kernel.
* `TauCeti.Contour.Cycle.exists_int_windingNumber_of_not_mem_trace` proves integer-valuedness off
  the trace.
* `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber` and
  `TauCeti.Contour.Cycle.windingNumber_eventuallyEq` prove local constancy on the trace complement,
  and `TauCeti.Contour.Cycle.windingOneOpen` packages the open set of points off the trace with
  winding number `1`.
* `TauCeti.Contour.Cycle.windingNumber_eq_zero_of_unbounded_component` proves vanishing on every
  unbounded component of the complement.

## References

* N. Hungerbühler and M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Section 2.
* L. Ahlfors, *Complex Analysis*, Chapter 4.
-/

public section

noncomputable section

open Bornology Complex MeasureTheory Set

open scoped Topology

namespace TauCeti.Contour.Cycle

/-- The winding number of a cycle is the coefficient-weighted sum of the winding numbers of the
curves in its canonical support. -/
theorem windingNumber_eq_sum_support (C : Cycle) (z : ℂ) :
    windingNumber z C =
      ∑ γ ∈ FreeAddCommGroup.support C,
        (FreeAddCommGroup.coeff γ C : ℂ) * TauCeti.Contour.windingNumber γ γ.a γ.b z := by
  conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of C]
  simp only [map_sum, map_zsmul, windingNumber_of, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]

/-- **Integer-valuedness off the trace.** The winding number of a contour cycle about a point
outside its trace is an integer. Each supported generator has an integer winding number there, and
the cycle value is their coefficient-weighted sum. -/
theorem exists_int_windingNumber_of_not_mem_trace (C : Cycle) {z : ℂ} (hz : z ∉ trace C) :
    ∃ n : ℤ, windingNumber z C = n := by
  classical
  have hgen : ∀ γ ∈ FreeAddCommGroup.support C,
      ∃ n : ℤ, TauCeti.Contour.windingNumber γ γ.a γ.b z = n := by
    intro γ hγ
    exact γ.absolutelyContinuousOnInterval.exists_int_windingNumber γ.source_eq_target
      fun ⟨t, ht, htz⟩ ↦ avoids_of_mem_support hz hγ t ht htz
  let n : AbsolutelyContinuousClosedCurve → ℤ := fun γ ↦
    if hγ : γ ∈ FreeAddCommGroup.support C then Classical.choose (hgen γ hγ) else 0
  have hn : ∀ γ ∈ FreeAddCommGroup.support C,
      TauCeti.Contour.windingNumber γ γ.a γ.b z = n γ := by
    intro γ hγ
    simpa only [n, dite_eq_left hγ] using Classical.choose_spec (hgen γ hγ)
  refine ⟨∑ γ ∈ FreeAddCommGroup.support C, FreeAddCommGroup.coeff γ C * n γ, ?_⟩
  rw [windingNumber_eq_sum_support]
  push_cast
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  rw [hn γ hγ]

/-- **Local constancy off the trace.** The winding number of a contour cycle, viewed as a function
on the complement of its trace, is locally constant. This is the finite-sum extension of local
constancy for the closed generator curves. -/
theorem isLocallyConstant_windingNumber (C : Cycle) :
    IsLocallyConstant (fun z : {z : ℂ // z ∉ trace C} ↦ windingNumber z C) := by
  classical
  have hterm : ∀ γ ∈ FreeAddCommGroup.support C,
      IsLocallyConstant (fun z : {z : ℂ // z ∉ trace C} ↦
        (FreeAddCommGroup.coeff γ C : ℂ) *
          TauCeti.Contour.windingNumber γ γ.a γ.b z) := by
    intro γ hγ
    let inclusion : {z : ℂ // z ∉ trace C} → {z : ℂ // z ∉ γ '' uIcc γ.a γ.b} :=
      fun z ↦ ⟨z, fun hz ↦ z.property (mem_trace_iff.mpr ⟨γ, hγ, hz⟩)⟩
    have hinclusion : Continuous inclusion := by fun_prop
    have hlocal :=
      γ.absolutelyContinuousOnInterval.isLocallyConstant_windingNumber γ.source_eq_target
    exact (IsLocallyConstant.const (FreeAddCommGroup.coeff γ C : ℂ)).mul
      (hlocal.comp_continuous hinclusion)
  have hsum_aux : ∀ (s : Finset AbsolutelyContinuousClosedCurve),
      s ⊆ FreeAddCommGroup.support C →
        IsLocallyConstant (fun z : {z : ℂ // z ∉ trace C} ↦
          ∑ γ ∈ s, (FreeAddCommGroup.coeff γ C : ℂ) *
            TauCeti.Contour.windingNumber γ γ.a γ.b z) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact IsLocallyConstant.of_constant _ fun _ _ ↦ rfl
    | @insert γ s hγs ih =>
        have hγC : γ ∈ FreeAddCommGroup.support C := hs (Finset.mem_insert_self γ s)
        have hsC : s ⊆ FreeAddCommGroup.support C := fun _ h ↦ hs (Finset.mem_insert_of_mem h)
        simpa only [Finset.sum_insert hγs] using
          (hterm γ hγC).comp₂ (ih hsC) (fun x y : ℂ ↦ x + y)
  have hsum := hsum_aux (FreeAddCommGroup.support C) Subset.rfl
  have heq : (fun z : {z : ℂ // z ∉ trace C} ↦ windingNumber z C) =
      fun z : {z : ℂ // z ∉ trace C} ↦ ∑ γ ∈ FreeAddCommGroup.support C,
        (FreeAddCommGroup.coeff γ C : ℂ) *
          TauCeti.Contour.windingNumber γ γ.a γ.b z := by
    funext z
    exact windingNumber_eq_sum_support C z
  rw [heq]
  exact hsum

/-- The winding number of a contour cycle is constant on each connected component of the
complement of its trace. -/
theorem windingNumber_eq_of_mem_connectedComponentIn {C : Cycle} {z₀ z₁ : ℂ}
    (hz₁ : z₁ ∈ connectedComponentIn (trace C)ᶜ z₀) :
    windingNumber z₁ C = windingNumber z₀ C := by
  have hz₀ : z₀ ∈ (trace C)ᶜ := by
    by_contra hz₀
    rw [connectedComponentIn_eq_empty hz₀] at hz₁
    exact hz₁
  rw [connectedComponentIn_eq_image hz₀] at hz₁
  obtain ⟨z₁, hz₁, rfl⟩ := hz₁
  exact (isLocallyConstant_windingNumber C).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent hz₁ mem_connectedComponent

/-- The winding number of a contour cycle eventually vanishes along the cocompact filter. The
same eventual set also lies outside the cycle's trace. -/
theorem windingNumber_eventually_zero_cocompact (C : Cycle) :
    ∀ᶠ z in Filter.cocompact ℂ, z ∉ trace C ∧ windingNumber z C = 0 := by
  classical
  have hgen : ∀ γ ∈ FreeAddCommGroup.support C,
      ∀ᶠ z in Filter.cocompact ℂ,
        z ∉ γ '' uIcc γ.a γ.b ∧ TauCeti.Contour.windingNumber γ γ.a γ.b z = 0 := fun γ _ ↦
    γ.absolutelyContinuousOnInterval.windingNumber_eventually_zero_cocompact γ.source_eq_target
  filter_upwards [(Filter.eventually_all_finset (FreeAddCommGroup.support C)).mpr hgen]
    with z hz
  constructor
  · rw [mem_trace_iff]
    rintro ⟨γ, hγ, hzγ⟩
    exact (hz γ hγ).1 hzγ
  · rw [windingNumber_eq_sum_support]
    exact Finset.sum_eq_zero fun γ hγ ↦ by rw [(hz γ hγ).2, mul_zero]

end TauCeti.Contour.Cycle

end
