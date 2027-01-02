module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Finiteness
import ComplexGeometry.Sheaf.Cohomology.Scalar.Zero
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ComplexGeometry.Sheaf.Cohomology.Scalar.Connecting
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# Euler characteristics for complexes with complex-linear differentials
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SheafScalars

open CategoryTheory CategoryTheory.Limits Opposite Module

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type} [Category.{0} I] {J : GrothendieckTopology I}
  [HasSheafify J AddCommGrpCat.{0}]
  [CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{0})}
  {a : SheafScalars S.X₁} {b : SheafScalars S.X₂} {c : SheafScalars S.X₃}
  (h : S.ShortExact) (hf : Compatible a b S.f) (hg : Compatible b c S.g)


theorem FiniteCohomology.eventually_eq_sum {A : Sheaf J AddCommGrpCat.{0}}
    {t : SheafScalars A} (ht : t.FiniteCohomology) :
    ∀ᶠ n in atTop, t.eulerChar =
      ∑ q ∈ Finset.range (n+1), (-1 : ℤ) ^ q * finrank ℂ (t.H q) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ht.bounded
  filter_upwards [eventually_ge_atTop b] with n hn
  apply finsum_eq_sum_of_support_subset
  intro q hq
  apply Finset.mem_range.mpr
  by_contra! he
  have := hb q (by omega)
  exact hq (by simp [finrank_zero_of_subsingleton])

variable (ha : a.FiniteCohomology) (hb : b.FiniteCohomology) (hc : c.FiniteCohomology)

include h hf hg ha hb hc

/-- The kernel at the left is accounted for in the preceding degree. -/
theorem finrank_difference (q : ℕ) :
    (finrank ℂ (a.H q) : ℤ) - finrank ℂ (b.H q) + finrank ℂ (c.H q) =
    (finrank ℂ (hf.map q).ker : ℤ) + finrank ℂ (connecting h hf hg q).range := by
  have := ha.finite q
  have := hb.finite q
  have := hc.finite q
  have h₁ := (hf.map q).finrank_range_add_finrank_ker
  have h₂ := (hg.map q).finrank_range_add_finrank_ker
  have h₃ := (connecting h hf hg q).finrank_range_add_finrank_ker
  rw [(exact_maps h hf hg q).linearMap_ker_eq] at h₂
  rw [(exact_connecting h hf hg q).linearMap_ker_eq] at h₃
  omega

theorem eulerChar_add : b.eulerChar = a.eulerChar + c.eulerChar := by
  have he (n : ℕ) :
      (∑ q ∈ Finset.range (n+1), (-1 : ℤ) ^ q * finrank ℂ (a.H q)) -
      (∑ q ∈ Finset.range (n+1), (-1 : ℤ) ^ q * finrank ℂ (b.H q)) +
      (∑ q ∈ Finset.range (n+1), (-1 : ℤ) ^ q * finrank ℂ (c.H q)) =
      (-1 : ℤ) ^ n * finrank ℂ (connecting h hf hg n).range := by
    induction n with
    | zero =>
      have := h.mono_f
      have hd := finrank_difference h hf hg ha hb hc 0
      rw [LinearMap.ker_eq_bot.mpr hf.injective_zero, finrank_bot] at hd
      simpa using hd
    | succ n ih =>
      have hd := finrank_difference h hf hg ha hb hc (n+1)
      rw [(connecting_exact h hf hg n).linearMap_ker_eq] at hd
      simp only [Finset.sum_range_succ _ (n+1), pow_succ _ n]
      linear_combination ih - (-1 : ℤ) ^ n * hd
  obtain ⟨n,h₁,h₂,h₃,hn⟩ := (ha.eventually_eq_sum.and
    (hb.eventually_eq_sum.and (hc.eventually_eq_sum.and hc.bounded))).exists
  have ht := he n
  have hz : (connecting h hf hg n).range = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  rw [hz, finrank_bot, Nat.cast_zero, mul_zero, ← h₁, ← h₂, ← h₃] at ht
  omega

end ComplexGeometry.SheafScalars
