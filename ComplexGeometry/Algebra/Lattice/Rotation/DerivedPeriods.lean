module

public import ComplexGeometry.Surface.Bielliptic.Group.Data
public import ComplexGeometry.Algebra.Lattice.Complex.AdjoinPeriod

/-!
# Differences of fibre periods under a rotation

These generate the vertical commutators of the action. The extra
translation contributes one more generator whose relative order is
exactly its period on the fibre elliptic curve.
-/

@[expose] public noncomputable section

namespace ComplexGeometry.BiellipticData

variable {n m : ℕ} (d : BiellipticData n m)

/-- The difference of the fibre rotation and the identity on the lattice. -/
def difference : d.fibre →+ d.fibre where
  toFun w := ⟨d.c * w.val - w.val, d.fibre.sub_mem (d.preserves _ w.property) w.property⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp [mul_add]; ring)

/-- The extra vertical commutator. -/
def extra : d.fibre := ⟨d.c * d.v - d.v, d.fixed⟩

def derivedPeriods : AddSubgroup d.fibre :=
  d.difference.range ⊔ AddSubgroup.zmultiples d.extra

theorem difference_val (x : d.fibre) : (d.difference x).val = (d.c - 1) * x.val := by
  simp [difference, sub_mul]

theorem extra_val : d.extra.val = (d.c - 1) * d.v := by simp [extra, sub_mul]

theorem difference_mem (x : d.fibre) : d.difference x ∈ d.derivedPeriods :=
  AddSubgroup.mem_sup_left (show d.difference x ∈ d.difference.range from ⟨x, rfl⟩)

theorem extra_mem : d.extra ∈ d.derivedPeriods :=
  AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)

theorem extra_period (k : ℕ) : k • d.extra ∈ d.difference.range ↔ m ∣ k := by
  rw [← d.period k]
  have he : ((k • d.extra : d.fibre) : ℂ) = (d.c - 1) * (k • d.v) := by
    change k • d.extra.val = _
    rw [d.extra_val, mul_smul_comm]
  constructor
  · rintro ⟨x, hx⟩
    have h : x.val = k • d.v := mul_left_cancel₀ (sub_ne_zero.mpr
      (d.primitive.ne_one d.nontrivial)) ((d.difference_val x).symm.trans
        ((congrArg Subtype.val hx).trans he))
    exact h ▸ x.property
  · intro hk
    refine ⟨⟨k • d.v, hk⟩, Subtype.ext ?_⟩
    rw [d.difference_val, he]

theorem derived_index : m * d.derivedPeriods.index = d.difference.range.index :=
  index_adjoin_period d.difference.range d.extra d.extra_period

theorem exists_difference_pow (k l : ℕ) (t : d.fibre) :
    ∃ w ∈ d.derivedPeriods, w.val = (d.c ^ k - 1) * (l • d.v + t.val) := by
  let w₀ := l • d.extra + d.difference t
  have h₀ : w₀ ∈ d.derivedPeriods :=
    d.derivedPeriods.add_mem (d.derivedPeriods.nsmul_mem d.extra_mem l) (d.difference_mem _)
  have he : w₀.val = (d.c - 1) * (l • d.v + t.val) := by
    change l • d.extra.val + (d.difference t).val = _
    rw [d.extra_val, d.difference_val, mul_add, mul_smul_comm]
  induction k with
  | zero => exact ⟨0, d.derivedPeriods.zero_mem, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, hh⟩ := ih
    refine ⟨d.difference w + w + w₀, d.derivedPeriods.add_mem
      (d.derivedPeriods.add_mem (d.difference_mem _) hw) h₀, ?_⟩
    simp only [Submodule.coe_add, d.difference_val, hh, he, pow_succ]
    ring

end ComplexGeometry.BiellipticData
