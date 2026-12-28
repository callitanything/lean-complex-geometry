module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.GroupTheory.OrderOfElement

/-!
# A compact level separating two ends of a space

A properly discontinuous transformation carrying the closed sublevel
strictly into the open sublevel is of infinite order. Each orbit has a
representative in the sublevel whose predecessor is outside the open sublevel.
-/

public section

open Set Function

namespace ComplexGeometry

theorem orbit_crosses_trapping_level {X G : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [Group G] [MulAction G X] [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
    {r : X → ℝ} (hr : Continuous r) (hK : IsCompact (r ⁻¹' {1})) (hx : ∃ x, r x = 1)
    {g : G} (hg : ∀ x, r x ≤ 1 → r (g • x) < 1) :
    ¬IsOfFinOrder g ∧ ∀ x, ∃ n : ℤ, r (g ^ n • x) ≤ 1 ∧ 1 ≤ r (g ^ (n - 1) • x) := by
  classical
  obtain ⟨w, hw⟩ := hx
  have hforward (x : X) (hxr : r x ≤ 1) : ∀ n : ℕ, r (g ^ n • x) ≤ 1 := by
    intro n
    induction n with
    | zero => simpa using hxr
    | succ n ih =>
      have := hg (g ^ n • x) ih
      simpa [pow_succ', mul_smul] using this.le
  have hpos (n : ℕ) (hn : 0 < n) : r (g ^ n • w) < 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := hg (g ^ k • w) (hforward w (le_of_eq hw) k)
    simpa [pow_succ', mul_smul] using h
  have hback_step (x : X) (hxr : 1 ≤ r x) : 1 < r (g⁻¹ • x) := by
    by_contra hn
    have hh := hg (g⁻¹ • x) (le_of_not_gt hn)
    simp only [smul_smul, mul_inv_cancel, one_smul] at hh
    linarith
  have hneg (n : ℕ) (hn : 0 < n) : 1 < r ((g ^ n)⁻¹ • w) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction k with
    | zero => simpa [hw] using hback_step w (le_of_eq hw.symm)
    | succ k ih =>
      have hh := hback_step ((g ^ (k + 1))⁻¹ • w) (ih (by omega)).le
      simpa [pow_succ, mul_inv_rev, mul_smul] using hh
  have hgInf : ¬IsOfFinOrder g := by
    intro hh
    obtain ⟨n, hn, hgn⟩ := hh.exists_pow_eq_one
    have hp := hpos n hn
    rw [hgn, one_smul, hw] at hp
    exact lt_irrefl _ hp
  refine ⟨hgInf, ?_⟩
  intro x
  let p := PathConnectedSpace.somePath w x
  let D : Set ℤ := {k | (((g ^ k) • ·) '' range p ∩ (r ⁻¹' {1})).Nonempty}
  have hD : D.Finite := by
    have hfin : {γ : G | ((γ • ·) '' range p ∩ (r ⁻¹' {1})).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image (isCompact_range p.continuous) hK
    exact hfin.preimage (injective_zpow_iff_not_isOfFinOrder.mpr hgInf).injOn
  obtain ⟨u, hu⟩ := hD.bddAbove
  obtain ⟨l, hl⟩ := hD.bddBelow
  let N : ℕ := u.natAbs + l.natAbs + 1
  have hN : 0 < N := by dsimp [N]; omega
  have hupper : u < (N : ℤ) := by
    have hh := Int.le_natAbs (a := u)
    have hnon : (0 : ℤ) ≤ (l.natAbs : ℤ) := by positivity
    simp only [Int.natCast_natAbs] at hh hnon
    dsimp [N]
    push_cast
    omega
  have hlower : -(N : ℤ) < l := by
    have hh := Int.le_natAbs (a := -l)
    have hnon : (0 : ℤ) ≤ (u.natAbs : ℤ) := by positivity
    simp only [Int.natAbs_neg, Int.natCast_natAbs] at hh
    simp only [Int.natCast_natAbs] at hnon
    dsimp [N]
    push_cast
    omega
  have hnpos : (N : ℤ) ∉ D := fun hn ↦ (not_le_of_gt hupper) (hu hn)
  have hnneg : -(N : ℤ) ∉ D := fun hn ↦ (not_le_of_gt hlower) (hl hn)
  have hno (k : ℤ) (hk : k ∉ D) (t : unitInterval) : r (g ^ k • p t) ≠ 1 := by
    intro ht
    apply hk
    exact ⟨g ^ k • p t, ⟨⟨p t, ⟨t, rfl⟩, rfl⟩, ht⟩⟩
  have hposx : r (g ^ (N : ℤ) • x) < 1 := by
    have hwpos : r (g ^ (N : ℤ) • w) < 1 := by simpa using hpos N hN
    by_contra hn
    have hxge : 1 ≤ r (g ^ (N : ℤ) • x) := le_of_not_gt hn
    have hc : Continuous (fun t : unitInterval ↦ r (g ^ (N : ℤ) • p t)) :=
      hr.comp (p.continuous.const_smul _)
    have hrange := intermediate_value_univ 0 1 hc ⟨by simpa using hwpos.le, by simpa using hxge⟩
    obtain ⟨t, ht⟩ := hrange
    exact hno (N : ℤ) hnpos t ht
  have hnegx : 1 < r (g ^ (-(N : ℤ)) • x) := by
    have hwneg : 1 < r (g ^ (-(N : ℤ)) • w) := by simpa using hneg N hN
    by_contra hn
    have hxle : r (g ^ (-(N : ℤ)) • x) ≤ 1 := le_of_not_gt hn
    have hc : Continuous (fun t : unitInterval ↦ r (g ^ (-(N : ℤ)) • p t)) :=
      hr.comp (p.continuous.const_smul _)
    have hrange := intermediate_value_univ 1 0 hc ⟨by simpa using hxle, by simpa using hwneg.le⟩
    obtain ⟨t, ht⟩ := hrange
    exact hno (-(N : ℤ)) hnneg t ht
  let y := g ^ (-(N : ℤ)) • x
  have hy : 1 < r y := hnegx
  have hcalc (q : ℕ) : g ^ q • y = g ^ ((q : ℤ) - N) • x := by
    dsimp [y]
    rw [← zpow_natCast g q, ← mul_smul, ← zpow_add]
    congr 2
  have hex : ∃ k : ℕ, r (g ^ k • y) ≤ 1 := by
    refine ⟨2 * N, ?_⟩
    rw [hcalc]
    have heq : ((2 * N : ℕ) : ℤ) - N = N := by push_cast; omega
    simpa only [heq] using hposx.le
  let k := Nat.find hex
  have hk : r (g ^ k • y) ≤ 1 := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  have hjbad : ¬ r (g ^ j • y) ≤ 1 := Nat.find_min hex (by omega : j < k)
  have hjge : 1 ≤ r (g ^ j • y) := (lt_of_not_ge hjbad).le
  rw [hcalc] at hk hjge
  refine ⟨(k : ℤ) - N, hk, ?_⟩
  have heq : (k : ℤ) - N - 1 = (j : ℤ) - N := by omega
  simpa only [heq] using hjge

end ComplexGeometry
