module

import ComplexGeometry.Topology.Covering.Deck.DeckInclusion
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Quotient
import ComplexGeometry.Topology.Covering.Deck.DeckAction

/-!
# Lifting periods through the intermediate space of a finite covering
-/

public section

open Function

namespace ComplexGeometry

variable {X Y Z W G H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W] [Group G] [Group H]
  [MulAction G X] [ContinuousConstSMul G X] [MulAction H Y] [ContinuousConstSMul H Y]
  [ConnectedSpace X] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [T2Space Y]
  {q : Y → Z} {π : Z → W} {f : X → Y}

omit [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [T2Space Y] in
theorem exists_smul_lift_period (hq : IsQuotientCoveringMap q H) (hf : Continuous f)
    (g : G) (he : ∀ x, q (f (g • x)) = q (f x)) :
    ∃ k : H, ∀ x, f (g • x) = k • f x := by
  obtain ⟨k, hk, _⟩ := existsUnique_smul_lift hq.isCoveringMap
    (fun g _ ↦ hq.map_smul g) (existsUnique_smul_of_quotient hq)
    hf (hf.comp (continuous_const_smul g)) (funext fun x ↦ (he x).symm)
  exact ⟨k, fun x ↦ (hk x).symm⟩

theorem exists_pow_lift_periods (hq : IsQuotientCoveringMap q H)
    (hπ : IsCoveringMap π) (hs : Surjective π) (hfin : ∀ w, Finite {z // π z = w}) :
    ∃ n : ℕ, 0 < n ∧ ∀ (f : X → Y), Continuous f →
      ∀ (g : G), (∀ x, π (q (f (g • x))) = π (q (f x))) →
        ∃ k : H, ∀ x, f (g ^ n • x) = k • f x := by
  obtain ⟨n, hn, hp⟩ := exists_pow_deckPostcomp hπ hfin hq.continuous
  have hd := isQuotientCoveringMap_comp_deck hq.isCoveringMap hπ hq.surjective hs
  refine ⟨n, hn, fun f hf g he ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_smul_lift_period hd hf g he
  have hpow (m : ℕ) (x : X) : f (g ^ m • x) = a ^ m • f x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_smul, ha, ih, pow_succ', mul_smul]
  obtain ⟨l, hl⟩ := hp a
  apply exists_smul_lift_period hq hf
  intro x
  rw [hpow, ← hl, deckPostcomp_smul]
  exact deck.proj_smul l _

end ComplexGeometry
