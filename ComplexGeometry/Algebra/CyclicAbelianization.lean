module

public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Abelianization of an extension by an infinite cyclic group

A surjection on the kernel which is invariant under the chosen lift extends
to a homomorphism. Its kernel must become trivial in the abelianization
of the entire group.
-/

public section

open Function

namespace ComplexGeometry

theorem exists_cyclic_abelianization {G L A : Type*} [Group G] [Group L] [AddCommGroup A]
    (i : L →* G) (hi : Injective i) (e : G →* Multiplicative ℤ) (he : e.ker = i.range)
    (t : G) (ht : (e t).toAdd = 1)
    (p : L →* Multiplicative A) (hp : Surjective p)
    (hinv : ∀ x : L, ∃ y : L, p y = p x ∧ t * i x = i y * t)
    (hk : ∀ x ∈ p.ker, i x ∈ commutator G) :
    ∃ f : G →* Multiplicative (ℤ × A), Group.IsAbelianization f ∧
      (f t).toAdd = (1, 0) ∧ ∀ x, (f (i x)).toAdd = (0, (p x).toAdd) := by
  classical
  have hdecomp (g : G) : ∃ x : L, g = i x * t ^ (e g).toAdd := by
    have hz : g * t ^ (-(e g).toAdd) ∈ i.range := by
      rw [← he]
      change e (g * t ^ (-(e g).toAdd)) = 1
      apply Multiplicative.ext
      simp [ht]
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, ?_⟩
    rw [hx, mul_assoc, ← zpow_add]
    simp
  have hneg (x : L) : ∃ y : L, p y = p x ∧ t⁻¹ * i x = i y * t⁻¹ := by
    have hx : t⁻¹ * i x * t ∈ i.range := by
      rw [← he]
      change e (t⁻¹ * i x * t) = 1
      have hm : e (i x) = 1 := by
        have hh : i x ∈ e.ker := he.symm ▸ ⟨x, rfl⟩
        exact hh
      simp [hm]
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, hz, hzt⟩ := hinv y
    have hzx : z = x := by
      apply hi
      rw [← mul_right_cancel_iff (a := t)]
      rw [← hzt, hy]
      simp [mul_assoc]
    refine ⟨y, ?_, ?_⟩
    · simpa [hzx] using hz.symm
    · rw [hy]
      simp [mul_assoc]
  have hconj (n : ℤ) (x : L) : ∃ y : L, p y = p x ∧ t ^ n * i x = i y * t ^ n := by
    induction n using Int.induction_on generalizing x with
    | zero => exact ⟨x, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih x
      obtain ⟨z, hz, hz'⟩ := hinv y
      refine ⟨z, hz.trans hy, ?_⟩
      rw [add_comm, zpow_add, zpow_one, mul_assoc, hy', ← mul_assoc, hz', mul_assoc]
    | pred n ih =>
      obtain ⟨y, hy, hy'⟩ := ih x
      obtain ⟨z, hz, hz'⟩ := hneg y
      refine ⟨z, hz.trans hy, ?_⟩
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, mul_assoc, hy',
        ← mul_assoc, hz', mul_assoc]
  let q : G → L := fun g ↦ Classical.choose (hdecomp g)
  have hq (g : G) : g = i (q g) * t ^ (e g).toAdd := Classical.choose_spec (hdecomp g)
  have hEi (x : L) : e (i x) = 1 := by
    have hx : i x ∈ e.ker := he.symm ▸ ⟨x, rfl⟩
    exact hx
  have hqi (x : L) : q (i x) = x := by
    apply hi
    have hh := hq (i x)
    simpa [hEi] using hh.symm
  have hqt : q t = 1 := by
    apply hi
    have hh := hq t
    simp only [ht, zpow_one] at hh
    have hx := congrArg (fun z : G ↦ z * t⁻¹) hh
    simpa [mul_assoc] using hx.symm
  have hprod (g j : G) : p (q (g * j)) = p (q g) * p (q j) := by
    obtain ⟨y, hy, hy'⟩ := hconj (e g).toAdd (q j)
    have hv : i (q (g * j)) = i (q g * y) := by
      apply mul_right_cancel (b := t ^ ((e g).toAdd + (e j).toAdd))
      calc
        _ = g * j := by simpa [map_mul] using (hq (g * j)).symm
        _ = (i (q g) * t ^ (e g).toAdd) * (i (q j) * t ^ (e j).toAdd) := by
          rw [← hq g, ← hq j]
        _ = i (q g * y) * t ^ ((e g).toAdd + (e j).toAdd) := by
          rw [map_mul, zpow_add]
          simp only [mul_assoc]
          rw [← mul_assoc (t ^ (e g).toAdd) (i (q j)), hy']
          simp [mul_assoc]
    rw [hi hv, map_mul, hy]
  let f : G →* Multiplicative (ℤ × A) :=
    { toFun := fun g ↦ Multiplicative.ofAdd ((e g).toAdd, (p (q g)).toAdd)
      map_one' := by
        apply Multiplicative.ext
        have hh := hq 1
        have hq1 : q 1 = 1 := by apply hi; simpa using hh.symm
        simp [hq1]
      map_mul' := by
        intro g j
        apply Multiplicative.ext
        simp [hprod] }
  have hft : (f t).toAdd = (1, 0) := by simp [f, ht, hqt]
  have hfi (x : L) : (f (i x)).toAdd = (0, (p x).toAdd) := by simp [f, hEi, hqi]
  refine ⟨f, ?_, hft, hfi⟩
  apply Group.IsAbelianization.of_ker_le
  · intro z
    obtain ⟨x, hx⟩ := hp (Multiplicative.ofAdd z.toAdd.2)
    refine ⟨i x * t ^ z.toAdd.1, ?_⟩
    apply Multiplicative.ext
    simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, hfi, hft]
    have hx' := congrArg Multiplicative.toAdd hx
    simp [hx', zsmul_zero]
  · intro g hg
    have hh := congrArg Multiplicative.toAdd hg
    have hz : (e g).toAdd = 0 ∧ (p (q g)).toAdd = 0 := by
      simpa [f, Prod.ext_iff] using hh
    have heg : e g = 1 := Multiplicative.ext (by simpa using hz.1)
    have hpg : p (q g) = 1 := Multiplicative.ext (by simpa using hz.2)
    have hgg : g = i (q g) := by simpa [heg] using hq g
    rw [hgg]
    exact hk _ hpg

end ComplexGeometry
