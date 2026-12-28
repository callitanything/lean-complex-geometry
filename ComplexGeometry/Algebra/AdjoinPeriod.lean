module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Index after adjoining one period to an additive subgroup
-/

public section

namespace ComplexGeometry

theorem index_adjoin_period {F : Type*} [AddCommGroup F]
    (H : AddSubgroup F) (v : F) {m : ℕ} (hp : ∀ l : ℕ, l • v ∈ H ↔ m ∣ l) :
    m * (H ⊔ AddSubgroup.zmultiples v).index = H.index := by
  let q := QuotientAddGroup.mk' H
  have hzero (l : ℕ) : l • q v = 0 ↔ m ∣ l := by
    rw [← map_nsmul]
    change ((l • v : F) : F ⧸ H) = 0 ↔ m ∣ l
    exact (QuotientAddGroup.eq_zero_iff _).trans (hp l)
  have horder : addOrderOf (q v) = m := by
    apply Nat.dvd_antisymm
    · exact (addOrderOf_dvd_iff_nsmul_eq_zero).mpr ((hzero m).mpr (dvd_refl m))
    · exact (hzero (addOrderOf (q v))).mp (addOrderOf_nsmul_eq_zero (q v))
  have hrel : H.relIndex (H ⊔ AddSubgroup.zmultiples v) = m := by
    have h := AddSubgroup.relIndex_ker (H ⊔ AddSubgroup.zmultiples v) q
    rw [QuotientAddGroup.ker_mk'] at h
    have hmap : H.map q = ⊥ := by
      calc
        H.map q = q.ker.map q := congrArg (fun S : AddSubgroup F ↦ S.map q)
          (QuotientAddGroup.ker_mk' H).symm
        _ = ⊥ := AddSubgroup.map_ker_self q
    rw [h, AddSubgroup.map_sup, hmap, bot_sup_eq, AddMonoidHom.map_zmultiples,
      Nat.card_zmultiples, horder]
  simpa only [hrel] using (AddSubgroup.relIndex_mul_index (show H ≤ H ⊔ AddSubgroup.zmultiples v from le_sup_left))

end ComplexGeometry
