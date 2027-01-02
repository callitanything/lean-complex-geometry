module

import ComplexGeometry.Algebra.LocalRing.BranchMultiplier
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# The total ring of fractions of a subalgebra separating all branches
-/

public section

open Function Set
open scoped nonZeroDivisors

namespace ComplexGeometry

namespace FiniteBranches

variable {R ι : Type*} [CommRing R] [IsDomain R] [Finite ι]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

theorem isFractionRing_of_multiplier {A : Subalgebra R (ι → R)}
    {b : ι → R} (hb : ∀ i, b i ≠ 0) (hm : ∀ a : ι → R, a * b ∈ A) :
    IsFractionRing A (ι → K) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hcoord (a : A) : a ∈ nonZeroDivisors A ↔ ∀ i, a.val i ≠ 0 := by
    rw [mem_nonZeroDivisors_iff_left]
    constructor
    · intro ha i hai
      let u : ι → R := fun j ↦ if j = i then 1 else 0
      let c : A := ⟨u * b, hm u⟩
      have hz : a * c = 0 := by
        apply Subtype.ext
        funext j
        by_cases hji : j = i
        · subst j
          simp [c, hai]
        · simp [c, u, hji]
      have hc := ha c hz
      have hi := congrFun (congrArg Subtype.val hc) i
      exact hb i (by simpa [c, u] using hi)
    · intro ha c hac
      apply Subtype.ext
      funext i
      have hi := congrFun (congrArg Subtype.val hac) i
      change a.val i * c.val i = 0 at hi
      exact (mul_eq_zero.mp hi).resolve_left (ha i)
  refine ⟨?_, ?_, ?_⟩
  · intro a
    apply Pi.isUnit_iff.mpr
    intro i
    apply isUnit_iff_ne_zero.mpr
    change (algebraMap R K) (a.val.val i) ≠ 0
    intro hz
    apply (hcoord a.val).mp a.property i
    apply IsFractionRing.injective R K
    simpa only [map_zero] using hz
  · intro z
    choose c hc using fun i ↦ IsLocalization.surj (nonZeroDivisors R) (z i)
    let num : A := ⟨(fun i ↦ (c i).1) * b, hm _⟩
    let den : A := ⟨(fun i ↦ ((c i).2 : R)) * b, hm _⟩
    have hd : den ∈ nonZeroDivisors A := (hcoord den).mpr (fun i ↦
      mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp (c i).2.property) (hb i))
    refine ⟨⟨num, ⟨den, hd⟩⟩, ?_⟩
    funext i
    change z i * (algebraMap R K) ((c i).2.val * b i) =
      (algebraMap R K) ((c i).1 * b i)
    rw [map_mul, map_mul, ← mul_assoc, hc i]
  · intro a c hac
    refine ⟨1, ?_⟩
    change (1 : A) * a = 1 * c
    simpa only [one_mul] using (show a = c from by
      apply Subtype.ext
      funext i
      apply IsFractionRing.injective R K
      exact congrFun hac i)

theorem isFractionRing {A : Subalgebra R (ι → R)}
    {v : ι → R} (hv : v ∈ A) (hi : Injective v) : IsFractionRing A (ι → K) := by
  obtain ⟨b, hb, hm⟩ := exists_multiplier hv hi
  exact isFractionRing_of_multiplier K hb hm

end FiniteBranches

end ComplexGeometry
