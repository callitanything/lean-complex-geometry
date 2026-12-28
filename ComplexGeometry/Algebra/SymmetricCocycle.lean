module

public import Mathlib.Algebra.Module.Projective

/-!
# Symmetric two-cocycles on a free abelian group
-/

public section

namespace ComplexGeometry

@[ext] private structure CocycleExtension (B A : Type*) where
  base : B
  fibre : A

/-- No normalization at zero is required. -/
theorem exists_symmetric_primitive {B A : Type*} [AddCommGroup B] [Module.Free ℤ B]
    [AddCommGroup A] (k : B → B → A)
    (hc : ∀ u v w, k u v + k (u + v) w = k v w + k u (v + w))
    (hs : ∀ u v, k u v = k v u) :
    ∃ q : B → A, ∀ u v, k u v = q u + q v - q (u + v) := by
  classical
  have hz (u : B) : k 0 u = k 0 0 := by
    have h := hc 0 0 u
    simp only [zero_add] at h
    exact (add_right_cancel h).symm
  let : Zero (CocycleExtension B A) := ⟨⟨0, -k 0 0⟩⟩
  let : Add (CocycleExtension B A) := ⟨fun x y ↦ ⟨x.base + y.base, x.fibre + y.fibre + k x.base y.base⟩⟩
  let : Neg (CocycleExtension B A) := ⟨fun x ↦ ⟨-x.base, -x.fibre - k x.base (-x.base) - k 0 0⟩⟩
  let : AddCommGroup (CocycleExtension B A) :=
    { zero := 0
      add := (· + ·)
      neg := Neg.neg
      nsmul := nsmulRec
      zsmul := zsmulRec
      zero_add := by
        intro x
        apply CocycleExtension.ext
        · change 0 + x.base = x.base
          exact zero_add _
        · change -k 0 0 + x.fibre + k 0 x.base = x.fibre
          rw [hz x.base]
          abel
      add_zero := by
        intro x
        apply CocycleExtension.ext
        · change x.base + 0 = x.base
          exact add_zero _
        · change x.fibre + -k 0 0 + k x.base 0 = x.fibre
          rw [hs x.base 0, hz x.base]
          abel
      add_assoc := by
        intro x y z
        apply CocycleExtension.ext
        · change (x.base + y.base) + z.base = x.base + (y.base + z.base)
          exact add_assoc _ _ _
        · change (x.fibre + y.fibre + k x.base y.base) + z.fibre + k (x.base + y.base) z.base =
            x.fibre + (y.fibre + z.fibre + k y.base z.base) + k x.base (y.base + z.base)
          calc
            _ = (x.fibre + y.fibre + z.fibre) + (k x.base y.base + k (x.base + y.base) z.base) := by abel
            _ = (x.fibre + y.fibre + z.fibre) + (k y.base z.base + k x.base (y.base + z.base)) := by rw [hc]
            _ = _ := by abel
      add_comm := by
        intro x y
        apply CocycleExtension.ext
        · exact add_comm _ _
        · change x.fibre + y.fibre + k x.base y.base = y.fibre + x.fibre + k y.base x.base
          rw [hs]
          abel
      neg_add_cancel := by
        intro x
        apply CocycleExtension.ext
        · change -x.base + x.base = 0
          exact neg_add_cancel _
        · change (-x.fibre - k x.base (-x.base) - k 0 0) + x.fibre + k (-x.base) x.base = -k 0 0
          rw [hs (-x.base) x.base]
          abel }
  let π : CocycleExtension B A →+ B :=
    { toFun := CocycleExtension.base
      map_zero' := rfl
      map_add' := by intros; rfl }
  let π' : CocycleExtension B A →ₗ[ℤ] B := π.toIntLinearMap
  have hsurj : Function.Surjective π' := fun b ↦ ⟨⟨b, 0⟩, rfl⟩
  obtain ⟨s, hsec⟩ := Module.projective_lifting_property π' LinearMap.id hsurj
  have hbase (u : B) : (s u).base = u := LinearMap.congr_fun hsec u
  refine ⟨fun u ↦ -(s u).fibre, ?_⟩
  intro u v
  have he := congrArg CocycleExtension.fibre (s.map_add u v)
  change (s (u + v)).fibre = (s u).fibre + (s v).fibre + k (s u).base (s v).base at he
  rw [hbase, hbase] at he
  change k u v = -(s u).fibre + -(s v).fibre - (-(s (u + v)).fibre)
  rw [he]
  abel

end ComplexGeometry
