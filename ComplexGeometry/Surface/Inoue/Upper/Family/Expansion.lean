module

import ComplexGeometry.Algebra.GroupAction.ExpandingAction
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperDiagonal
public import ComplexGeometry.Surface.Inoue.Plane
public import Mathlib.GroupTheory.Nilpotent
import ComplexGeometry.Algebra.GroupExtension.Central.VirtualNilpotence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Subgroups containing a horizontal dilation and a translation

The power of the height governing the square norm of the determinant
can be one or two in the surface applications.
-/

@[expose] public section

open Function

namespace ComplexGeometry.UpperAffine

/-- The three conditions are stable under passage to finite-index subgroups. -/
structure Expanding (H : Subgroup UpperAffine) : Prop where
  volume : ∃ k : ℕ, 0 < k ∧ H ≤ volumeGroup k
  scale : ∃ g ∈ H, 1 < g.a ∧ g.b = 0
  period : ∃ g ∈ H, g.a = 1 ∧ g.b ≠ 0 ∧ g.r = 1

variable {H : Subgroup UpperAffine} (h : Expanding H)

theorem pow_b_zero {g : UpperAffine} (hb : g.b = 0) (n : ℕ) : (g ^ n).b = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, hb]

theorem pow_b_of_one {g : UpperAffine} (ha : g.a = 1) (n : ℕ) : (g ^ n).b = n * g.b := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [pow_succ, ha, ih]
    ring

namespace Expanding

include h

theorem of_finiteIndex (K : Subgroup H) [K.FiniteIndex] :
    Expanding (K.map H.subtype) := by
  obtain ⟨k, hk, hv⟩ := h.volume
  obtain ⟨g, hg, hg', hb⟩ := h.scale
  obtain ⟨t, ht, ha, ht', hr⟩ := h.period
  obtain ⟨i, hi, _, hgi⟩ := K.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := K)) ⟨g, hg⟩
  obtain ⟨j, hj, _, htj⟩ := K.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := K)) ⟨t, ht⟩
  refine ⟨⟨k, hk, ?_⟩, ⟨g ^ i, ⟨_, hgi, rfl⟩, ?_, pow_b_zero hb _⟩,
    ⟨t ^ j, ⟨_, htj, rfl⟩, by simp [ha], ?_, by simp [hr]⟩⟩
  · rintro _ ⟨x, _, rfl⟩
    exact hv x.property
  · rw [pow_a]
    exact one_lt_pow₀ hg' hi.ne'
  rw [pow_b_of_one ha]
  exact mul_ne_zero (by exact_mod_cast hj.ne') ht'

theorem det_zpow_ne_one {g : UpperAffine} (hg : g ∈ H) (ha : 1 < g.a)
    {m : ℤ} (hm : m ≠ 0) : det g ^ m ≠ 1 := by
  obtain ⟨k, hk, hv⟩ := h.volume
  have he : ‖det g‖ ^ 2 = g.a ^ k := hv hg
  have hne : ‖det g‖ ≠ 1 := by
    intro he'
    have := one_lt_pow₀ ha hk.ne'
    rw [← he, he', one_pow] at this
    exact lt_irrefl _ this
  intro hpow
  apply hm ((zpow_eq_one_iff_right₀ (norm_nonneg _) hne).mp ?_)
  rw [← norm_zpow, hpow, norm_one]

theorem not_virtuallyNilpotent : ¬ Group.IsVirtuallyNilpotent H := by
  obtain ⟨g, hg, hg', hb⟩ := h.scale
  obtain ⟨t, ht, ha, ht', _⟩ := h.period
  apply not_virtuallyNilpotent_of_dilation (fun x : InouePlane ↦ x.val.1.re)
    (⟨g, hg⟩ : H) ⟨t, ht⟩ hg' ht'
  · intro x
    change (g.affine.apply x.val).1.re = _
    simp [affine, AffineFiberMap.apply, hb]
  intro x
  change (t.affine.apply x.val).1.re = _
  simp [affine, AffineFiberMap.apply, ha]

theorem fundamentalGroup {Y : Type*} [TopologicalSpace Y] {p : InouePlane → Y}
    (hp : IsQuotientCoveringMap p H) (y : Y) :
    Group.IsSolvable (FundamentalGroup Y y) ∧
      ¬ Group.IsVirtuallyNilpotent (FundamentalGroup Y y) := by
  obtain ⟨e⟩ := InouePlane.fundamentalGroup hp y
  refine ⟨Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective, fun hv ↦ ?_⟩
  apply h.not_virtuallyNilpotent
  apply virtuallyNilpotent_of_finiteIndex e.toMonoidHom _ hv
  rw [MonoidHom.range_eq_top.mpr e.surjective]
  infer_instance

end Expanding

end ComplexGeometry.UpperAffine
