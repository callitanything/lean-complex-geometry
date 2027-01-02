module

import ComplexGeometry.Algebra.Affine.UpperHalfPlane.LevelCharacters
import ComplexGeometry.Algebra.GroupExtension.Central.ClassTwoCharacters
import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicRank
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The first rank of finite-index subgroups in a cyclic extension

The kernel has nilpotency class at most two. No positive power of the
distinguished conjugation fixes a nonzero element of an abelian quotient
which detects real characters of the kernel.
-/

public section

open Function
open scoped commutatorElement

namespace ComplexGeometry

variable {L G A : Type*} [Group L] [Group G] [AddCommGroup A] [Module.Finite ℤ A]

private theorem extension_invariant (i : L →* G) {K : Subgroup G} [K.FiniteIndex]
    {t : G} (ht : t ∈ K) (χ : RealCharacters K) (ψ : RealCharacters L)
    (hψ : ∀ x : L, ∀ hx : i x ∈ K, ψ (.ofMul x) = χ (.ofMul ⟨i x, hx⟩))
    {x y : L} (h : t * i x = i y * t) : ψ (.ofMul y) = ψ (.ofMul x) := by
  obtain ⟨k, hk, _, hx⟩ := K.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := K)) (i x)
  have hpow : t * i (x ^ k) = i (y ^ k) * t := by
    rw [map_pow, map_pow]
    exact (show SemiconjBy t (i x) (i y) from h).pow_right k
  rw [← map_pow] at hx
  have hy : i (y ^ k) ∈ K := by
    rw [show i (y ^ k) = t * i (x ^ k) * t⁻¹ from (mul_inv_eq_iff_eq_mul.mpr hpow).symm]
    exact K.mul_mem (K.mul_mem ht hx) (K.inv_mem ht)
  let a : K := ⟨t, ht⟩
  let u : K := ⟨i (x ^ k), hx⟩
  let v : K := ⟨i (y ^ k), hy⟩
  have he : a * u = v * a := Subtype.ext hpow
  have hr := congrArg (fun z : K ↦ χ (.ofMul z)) he
  simp only [ofMul_mul, map_add] at hr
  have hr' : ψ (.ofMul (y ^ k)) = ψ (.ofMul (x ^ k)) := by
    rw [hψ _ hy, hψ _ hx]
    exact add_left_cancel ((add_comm _ _).trans hr.symm)
  apply nsmul_right_injective hk.ne'
  simpa using hr'

theorem rank_characters_eq_one_of_extension (i : L →* G)
    (hc : ∀ a b : L, Commute a ⁅a, b⁆)
    (p : L →* Multiplicative A) (hp : Surjective p)
    (ht : ∀ x ∈ p.ker, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ commutator L)
    (e : G →* Multiplicative ℤ) (he : e.ker = i.range)
    (s : G) (hs : e s ≠ 1)
    (hT : ∀ n : ℕ, 0 < n → ∃ T : A →+ A, (∀ a : A, T a = a → a = 0) ∧
      ∀ x : L, ∃ y : L, (p y).toAdd = T (p x).toAdd ∧ s ^ n * i x = i y * s ^ n)
    (K : Subgroup G) [K.FiniteIndex] :
    Cardinal.toENat (Module.rank ℝ (RealCharacters K)) = 1 := by
  obtain ⟨n, hn, _, hsn⟩ := K.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := K)) s
  apply rank_characters_eq_one_of_cyclic (e.comp K.subtype)
  · refine ⟨⟨s ^ n, hsn⟩, ?_⟩
    change e (s ^ n) ≠ 1
    rw [map_pow]
    intro h
    apply hs
    have hnz : n • (e s).toAdd = 0 := by simpa using congrArg Multiplicative.toAdd h
    exact Multiplicative.ext ((nsmul_eq_zero_iff.mp hnz).resolve_right hn.ne')
  intro χ g hg
  let M := K.comap i
  let j : M →* K :=
    { toFun := fun x ↦ ⟨i x.val, x.property⟩
      map_one' := Subtype.ext i.map_one
      map_mul' x y := Subtype.ext (i.map_mul _ _) }
  obtain ⟨ψ, hψ⟩ := (characterPullback_bijective_of_class_two hc M).surjective
    (characterPullback j χ)
  have hres (l : L) (hl : i l ∈ K) : ψ (.ofMul l) = χ (.ofMul ⟨i l, hl⟩) :=
    congrArg (fun c : RealCharacters M ↦ c (.ofMul ⟨l, hl⟩)) hψ
  obtain ⟨T, hfix, hconj⟩ := hT n hn
  have hz : ψ = 0 := by
    apply character_eq_zero_of_level p hp ht T hfix
    intro x
    obtain ⟨y, hy, hy'⟩ := hconj x
    exact ⟨y, hy, extension_invariant i hsn χ ψ hres hy'⟩
  have hi : g.val ∈ i.range := he ▸ (show g.val ∈ e.ker from hg)
  obtain ⟨l, hl⟩ := hi
  have hk : i l ∈ K := hl.symm ▸ g.property
  have hr := hres l hk
  rw [hz, show (⟨i l, hk⟩ : K) = g from Subtype.ext hl] at hr
  exact hr.symm

end ComplexGeometry
