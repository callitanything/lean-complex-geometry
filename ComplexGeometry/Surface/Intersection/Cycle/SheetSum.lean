module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.Surface.Intersection.Cycle.ProperIntersection

/-!
# Summing over a finite set with a constant number of sheets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

theorem finite_preimage_of_card_fiber {M Y : Type*} {p : Y → M} {S : Set M} (h : S.Finite)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n) :
    (p ⁻¹' S).Finite := by
  apply (h.biUnion (fun x _ ↦ show (p ⁻¹' {x}).Finite from
    finite_coe_iff.mp (Nat.finite_of_card_ne_zero ((hc x).trans_ne hn.ne')))).subset
  exact fun y hy ↦ mem_biUnion hy (show y ∈ p ⁻¹' {p y} from rfl)

theorem sum_preimage_of_card_fiber {M Y : Type*} {p : Y → M} {S : Set M} (h : S.Finite)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n)
    (hf : (p ⁻¹' S).Finite) (f : M → ℤ) :
    ∑ y ∈ hf.toFinset, f (p y) = (n : ℤ) * ∑ x ∈ h.toFinset, f x := by
  classical
  have hw : ∀ y ∈ hf.toFinset, p y ∈ h.toFinset :=
    fun y hy ↦ h.mem_toFinset.mpr (hf.mem_toFinset.mp hy)
  rw [← Finset.sum_fiberwise_of_maps_to hw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  let F := p ⁻¹' {x}
  have hF : F.Finite :=
    finite_coe_iff.mp (Nat.finite_of_card_ne_zero ((hc x).trans_ne hn.ne'))
  have he : {y ∈ hf.toFinset | p y = x} = hF.toFinset := by
    ext y
    simp only [F,Finset.mem_filter,Set.Finite.mem_toFinset,mem_preimage,mem_singleton_iff]
    exact and_iff_right_of_imp fun e ↦ e.symm ▸ h.mem_toFinset.mp hx
  have hn' : hF.toFinset.card = n := by
    rw [← Set.ncard_eq_toFinset_card F hF,← Nat.card_coe_set_eq]
    exact hc x
  rw [he]
  calc
    _ = ∑ _y ∈ hF.toFinset, f x :=
      Finset.sum_congr rfl fun y hy ↦ congrArg f (show p y = x from hF.mem_toFinset.mp hy)
    _ = _ := by rw [Finset.sum_const,hn',nsmul_eq_mul]

end ComplexGeometry
