module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Int.Basic

/-!
# Ordered bases of two elements in an additive group
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  {g d d' z : G}

/-- Every element has unique coordinates in the indicated order. -/
def IsIntegerBasisPair (g d : G) : Prop :=
  Bijective (fun c : ℤ × ℤ ↦ c.1 • g + c.2 • d)

theorem IsIntegerBasisPair.map_iff (f : G →+ H) (hf : Bijective f) :
    IsIntegerBasisPair (f g) (f d) ↔ IsIntegerBasisPair g d := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      apply h.injective
      simpa only [map_add, map_zsmul] using congrArg f hxy
    · intro x
      obtain ⟨c, hc⟩ := h.surjective (f x)
      refine ⟨c, hf.injective ?_⟩
      simpa only [map_add, map_zsmul] using hc
  · intro h
    constructor
    · intro x y hxy
      apply h.injective
      apply hf.injective
      simpa only [map_add, map_zsmul] using hxy
    · intro y
      obtain ⟨x, rfl⟩ := hf.surjective y
      obtain ⟨c, hc⟩ := h.surjective x
      refine ⟨c, ?_⟩
      simpa only [map_add, map_zsmul] using congrArg f hc

theorem IsIntegerBasisPair.eq_coords (h : IsIntegerBasisPair g d) {a b c k : ℤ}
    (he : a • g + b • d = c • g + k • d) : a = c ∧ b = k := by
  have hh := h.injective (show (a, b).1 • g + (a, b).2 • d =
    (c, k).1 • g + (c, k).2 • d from he)
  exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩

theorem IsIntegerBasisPair.exists_coords (h : IsIntegerBasisPair g d) (x : G) :
    ∃ a b : ℤ, a • g + b • d = x := by
  obtain ⟨⟨a, b⟩, he⟩ := h.surjective x
  exact ⟨a, b, he⟩

theorem IsIntegerBasisPair.neg_right (h : IsIntegerBasisPair g d) :
    IsIntegerBasisPair g (-d) := by
  constructor
  · intro x y hxy
    have he : x.1 • g + (-x.2) • d = y.1 • g + (-y.2) • d := by
      simpa only [neg_zsmul, zsmul_neg] using hxy
    have hc := h.eq_coords he
    exact Prod.ext hc.1 (neg_injective hc.2)
  · intro x
    obtain ⟨a, b, he⟩ := h.exists_coords x
    refine ⟨(a, -b), ?_⟩
    simpa only [neg_zsmul, zsmul_neg, neg_neg] using he

end ComplexGeometry
