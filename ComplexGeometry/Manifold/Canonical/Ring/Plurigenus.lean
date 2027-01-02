module

import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity
import ComplexGeometry.Algebra.LinearMap.SectionProduct
public import ComplexGeometry.Manifold.Canonical.Section.PowerOperations
import ComplexGeometry.Manifold.Canonical.Ring.Torsion

/-!
# Plurigenera and multiples of a fixed degree

On a compact connected complex manifold, a single plurigenus greater than one
forces at least linear growth along the multiples of that degree. In particular
one can test boundedness on the multiples of any fixed positive integer.
-/

public noncomputable section

open Module
open scoped ContDiff Manifold

namespace ComplexGeometry

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The dimension of the space of sections of the m-th canonical power.
Use on a compact Hausdorff complex manifold with finite-dimensional model.
We also allow m = 0 for the constant term of the canonical ring. -/
@[expose] def plurigenus (m : ℕ) : ℕ :=
  finrank ℂ (canonicalPower E M (m : ℤ))

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

theorem plurigenus_eq_zero_iff (m : ℕ) :
    plurigenus E M m = 0 ↔ canonicalPower E M (m : ℤ) = ⊥ := by
  have := finiteDimensional_canonicalPower E M (m : ℤ)
  exact Submodule.finrank_eq_zero

theorem plurigenus_pos_iff (m : ℕ) :
    0 < plurigenus E M m ↔ ∃ f ∈ canonicalPower E M (m : ℤ), f ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, plurigenus_eq_zero_iff]
  exact ⟨Submodule.exists_mem_ne_zero_of_ne_bot,
    fun ⟨f, hf, hne⟩ he ↦ hne ((Submodule.eq_bot_iff _).mp he f hf)⟩

variable [ConnectedSpace M]

omit [FiniteDimensional ℂ E] [T2Space M] in
@[simp] theorem plurigenus_zero : plurigenus E M 0 = 1 := by
  unfold plurigenus
  rw [Nat.cast_zero]
  exact finrank_canonicalPower_of_frame (AddSubgroup.zero_mem _)

/-- Triviality detected by two section spaces. -/
theorem mem_trivialDegrees_iff_both_pos (m : ℤ) :
    m ∈ trivialDegrees E M ↔
      0 < finrank ℂ (canonicalPower E M m) ∧ 0 < finrank ℂ (canonicalPower E M (-m)) := by
  have := finiteDimensional_canonicalPower E M m
  have := finiteDimensional_canonicalPower E M (-m)
  simp only [mem_trivialDegrees_iff_opposite_ne_bot, Nat.pos_iff_ne_zero, ne_eq,
    Submodule.finrank_eq_zero]

/-- Dimension inequality for any two nonempty integral canonical systems. -/
theorem finrank_canonicalPower_add {m n : ℤ}
    (hm : canonicalPower E M m ≠ ⊥) (hn : canonicalPower E M n ≠ ⊥) :
    finrank ℂ (canonicalPower E M m) + finrank ℂ (canonicalPower E M n) ≤
      finrank ℂ (canonicalPower E M (m + n)) + 1 := by
  have := finiteDimensional_canonicalPower E M m
  have := finiteDimensional_canonicalPower E M n
  have := finiteDimensional_canonicalPower E M (m + n)
  exact finrank_add_le_of_section_mul hm hn
    (fun _ hf _ hg ↦ mul_mem_canonicalPower hf hg)
    (fun _ hf _ hg ↦ mul_ne_zero_canonicalPower hf hg)

theorem plurigenus_add {m n : ℕ} (hm : 0 < plurigenus E M m) (hn : 0 < plurigenus E M n) :
    plurigenus E M m + plurigenus E M n ≤ plurigenus E M (m + n) + 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, plurigenus_eq_zero_iff] at hm hn
  unfold plurigenus
  rw [Nat.cast_add]
  exact finrank_canonicalPower_add E M hm hn

theorem plurigenus_mul_lower_bound {m : ℕ} (hm : 0 < plurigenus E M m) (k : ℕ) :
    k * (plurigenus E M m - 1) + 1 ≤ plurigenus E M (k * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := plurigenus_add E M (m := k * m) (by omega) hm
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

/-- Bounded plurigenera on a progression through zero force the sharp bound
in every positive degree. This also works if the bound is only eventual. -/
theorem plurigenera_le_one_of_bounded_multiples {d : ℕ} (hd : 0 < d)
    (h : ∃ B N : ℕ, ∀ k ≥ N, plurigenus E M (d * k) ≤ B) :
    ∀ m : ℕ, 0 < m → plurigenus E M m ≤ 1 := by
  obtain ⟨B, N, h⟩ := h
  intro m hm
  by_contra! h2
  let k := B + N + 1
  have hk : k ≤ k * m := Nat.le_mul_of_pos_right k hm
  have hdk : k ≤ d * k := Nat.le_mul_of_pos_left k hd
  have hb := h (k * m) (by unfold k at *; omega)
  rw [← mul_assoc] at hb
  have hg := plurigenus_mul_lower_bound E M (show 0 < plurigenus E M m by omega) (d * k)
  have hl := Nat.le_mul_of_pos_right (d * k) (show 0 < plurigenus E M m - 1 by omega)
  unfold k at *
  omega

theorem plurigenera_le_one_iff_multiples {d : ℕ} (hd : 0 < d) :
    (∀ m : ℕ, 0 < m → plurigenus E M m ≤ 1) ↔
      (∀ k : ℕ, 0 < k → plurigenus E M (d * k) ≤ 1) := by
  refine ⟨fun h k hk ↦ h _ (Nat.mul_pos hd hk), fun h ↦ ?_⟩
  exact plurigenera_le_one_of_bounded_multiples E M hd ⟨1, 1, h⟩

theorem plurigenera_eq_zero_iff_multiples {d : ℕ} (hd : 0 < d) :
    (∀ m : ℕ, 0 < m → plurigenus E M m = 0) ↔
      (∀ k : ℕ, 0 < k → plurigenus E M (d * k) = 0) := by
  refine ⟨fun h k hk ↦ h _ (Nat.mul_pos hd hk), fun h m hm ↦ ?_⟩
  by_contra hn
  have hle := plurigenus_mul_lower_bound E M (Nat.pos_of_ne_zero hn) d
  rw [h m hm] at hle
  omega

end ComplexGeometry
