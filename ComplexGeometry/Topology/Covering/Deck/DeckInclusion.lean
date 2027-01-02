module

public import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Inclusion of deck groups in a tower of covers

The subgroup of deck maps fixing the intermediate projection need not
be normal. Finite fibers of the lower map suffice for finite index.
-/

@[expose] public section

open Function Set

namespace ComplexGeometry

variable {X Y Z : Type*} [TopologicalSpace X]

/-- A symmetry of the upper projection also fixes the composite. -/
def deckPostcomp (p : X → Y) (q : Y → Z) : deck p →* deck (q ∘ p) where
  toFun g := ⟨g.val, by funext x; exact congrArg q (deck.proj_smul g x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem deckPostcomp_smul (p : X → Y) (q : Y → Z) (g : deck p) (x : X) :
    deckPostcomp p q g • x = g • x := rfl

theorem deckPostcomp_injective (p : X → Y) (q : Y → Z) :
    Injective (deckPostcomp p q) := by
  intro g h he
  have hval := congrArg Subtype.val he
  exact Subtype.ext hval

variable [TopologicalSpace Y] [TopologicalSpace Z] [ConnectedSpace X] {p : X → Y} {q : Y → Z}

theorem finiteIndex_deckPostcomp (hq : IsCoveringMap q) (hf : ∀ z, Finite {y // q y = z})
    (hp : Continuous p) : (deckPostcomp p q).range.FiniteIndex := by
  classical
  let K := (deckPostcomp p q).range
  let x : X := Classical.choice (inferInstance : Nonempty X)
  have hrel (g h : deck (q ∘ p)) :
      g⁻¹ * h ∈ K ↔ p (g⁻¹ • x) = p (h⁻¹ • x) := by
    constructor
    · rintro ⟨k, hk⟩
      have hk' : ∀ z, p ((g⁻¹ * h) • z) = p z := by
        intro z
        rw [← hk, deckPostcomp_smul]
        exact deck.proj_smul k z
      have hh := hk' (h⁻¹ • x)
      rw [mul_smul, smul_inv_smul] at hh
      exact hh
    · intro he
      have hcomp : q ∘ (p ∘ fun z ↦ g⁻¹ • z) = q ∘ (p ∘ fun z ↦ h⁻¹ • z) := by
        funext z
        exact (deck.proj_smul g⁻¹ z).trans (deck.proj_smul h⁻¹ z).symm
      have heq := hq.eq_of_comp_eq (hp.comp (continuous_const_smul g⁻¹))
        (hp.comp (continuous_const_smul h⁻¹)) hcomp x he
      have hk : p ∘ ((g⁻¹ * h : deck (q ∘ p)) : X ≃ₜ X) = p := by
        funext z
        change p ((g⁻¹ * h) • z) = p z
        rw [mul_smul]
        have hh := congrFun heq (h • z)
        change p (g⁻¹ • (h • z)) = p (h⁻¹ • (h • z)) at hh
        rw [inv_smul_smul] at hh
        exact hh
      exact ⟨⟨(g⁻¹ * h).val, hk⟩, Subtype.ext rfl⟩
  let φ : deck (q ∘ p) → {y // q y = q (p x)} := fun g ↦
    ⟨p (g⁻¹ • x), deck.proj_smul g⁻¹ x⟩
  let F : deck (q ∘ p) ⧸ K → {y // q y = q (p x)} :=
    Quotient.lift φ (by
      intro g h hh
      apply Subtype.ext
      exact (hrel g h).mp (QuotientGroup.leftRel_apply.mp hh))
  have hF : Injective F := by
    intro a b hab
    induction a using Quotient.inductionOn with
    | _ g =>
      induction b using Quotient.inductionOn with
      | _ h =>
        apply Quotient.sound
        apply QuotientGroup.leftRel_apply.mpr
        apply (hrel g h).mpr
        exact congrArg Subtype.val hab
  let : Finite {y // q y = q (p x)} := hf _
  let : Finite (deck (q ∘ p) ⧸ K) := Finite.of_injective F hF
  exact Subgroup.finiteIndex_of_finite_quotient

theorem exists_pow_deckPostcomp (hq : IsCoveringMap q) (hf : ∀ z, Finite {y // q y = z})
    (hp : Continuous p) :
    ∃ n : ℕ, 0 < n ∧ ∀ g : deck (q ∘ p), ∃ h : deck p, deckPostcomp p q h = g ^ n := by
  let K := (deckPostcomp p q).range
  have hK : K.FiniteIndex := finiteIndex_deckPostcomp hq hf hp
  let : K.FiniteIndex := hK
  refine ⟨K.index.factorial, Nat.factorial_pos _, ?_⟩
  intro g
  have hm : g ^ K.index.factorial ∈ K :=
    K.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero g
      (fun m hm hm' ↦ Nat.dvd_factorial hm hm')
  exact hm

end ComplexGeometry
