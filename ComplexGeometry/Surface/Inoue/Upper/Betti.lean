module

import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicExtensionRank
import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperCommutator
import ComplexGeometry.Topology.Covering.Quotient.IntermediateGroup
public import ComplexGeometry.Surface.Inoue.Upper.Family.Extension
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Topology.Covering.Deck.CoverTower
import TauCeti.Topology.Algebra.ConstMulAction

/-!
# First Betti number on all connected finite covers of an expanding quotient
-/

public section

open Function

namespace ComplexGeometry.UpperExtension

variable (d : UpperExtension)

theorem step_exponent_ne : d.exponent ⟨d.step, d.step_mem⟩ ≠ 1 := by
  intro he
  have h := d.pow_exponent ⟨d.step, d.step_mem⟩
  rw [he, show (1 : Multiplicative ℤ).toAdd = 0 from rfl, zpow_zero] at h
  exact d.expands.ne h

theorem rank_one {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    (p : d.level →* Multiplicative A) (hp : Surjective p)
    (ht : ∀ x ∈ p.ker, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ commutator d.level)
    (T : A →+ A) (hn : ∀ n : ℕ, 0 < n → ∀ a : A, T^[n] a = a → a = 0)
    (he : ∀ x : d.level, ∃ y : d.level, (p y).toAdd = T (p x).toAdd ∧
      d.step * x.val = y.val * d.step) (K : Subgroup d.group) [K.FiniteIndex] :
    Cardinal.toENat (Module.rank ℝ (RealCharacters K)) = 1 := by
  apply rank_characters_eq_one_of_extension d.inclusion (UpperAffine.class_two d.unit)
    p hp ht d.exponent d.ker_exponent _ d.step_exponent_ne _ K
  intro n hpos
  have hadd (x y : A) : T^[n] (x + y) = T^[n] x + T^[n] y := by
    clear hpos
    induction n with
    | zero => rfl
    | succ n ih => simp only [iterate_succ_apply', ih, map_add]
  refine ⟨AddMonoidHom.mk' _ hadd, hn n hpos, fun x ↦ ?_⟩
  suffices ∃ y : d.level, (p y).toAdd = T^[n] (p x).toAdd ∧
      d.step ^ n * x.val = y.val * d.step ^ n by
    obtain ⟨y, hy, hg⟩ := this
    exact ⟨y, hy, Subtype.ext hg⟩
  clear hpos hadd
  induction n with
  | zero => exact ⟨x, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy, h⟩ := ih
    obtain ⟨z, hz, h'⟩ := he y
    refine ⟨z, ?_, ?_⟩
    · rw [iterate_succ_apply', ← hy, hz]
    rw [pow_succ', mul_assoc, h, ← mul_assoc, h', mul_assoc]

variable {Y : Type*} [TopologicalSpace Y] {p : InouePlane → Y}
  (hp : IsQuotientCoveringMap p d.group)
  (hr : ∀ K : Subgroup d.group, K.FiniteIndex →
    Cardinal.toENat (Module.rank ℝ (RealCharacters K)) = 1)

include hp hr

theorem firstBettiNumber_cover {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {π : X → Y} (hc : IsCoveringMap π) (hf : ∀ y, Finite {x // π x = y}) :
    firstBettiNumber X = 1 := by
  obtain ⟨q, K, hK, hq, _⟩ := exists_subgroup_quotient_lift hp hc hf
  let x := q InouePlane.base
  obtain ⟨e⟩ := nonempty_fundamentalGroup_equiv_of_quotient hq x
  exact (firstBettiNumber_eq_of_fundamentalGroup x e).trans (hr K hK)

theorem firstBettiNumber_eq_one : firstBettiNumber Y = 1 := by
  have := hp.surjective.pathConnectedSpace hp.continuous
  let y := p InouePlane.base
  obtain ⟨e⟩ := InouePlane.fundamentalGroup hp y
  rw [firstBettiNumber_eq_of_fundamentalGroup y (e.trans Subgroup.topEquiv.symm)]
  exact hr _ inferInstance

end ComplexGeometry.UpperExtension
