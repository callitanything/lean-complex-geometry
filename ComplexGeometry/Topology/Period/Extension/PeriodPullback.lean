module

import ComplexGeometry.Topology.Covering.Quotient.QuotientPullback
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import ComplexGeometry.Topology.Map.LocalHomeomorphism.CoverPullback
import ComplexGeometry.Topology.Connectedness.TraceConnected
import ComplexGeometry.Topology.Period.Character.CoverPeriod
import ComplexGeometry.Topology.Period.Cocycle.PeriodBoundary
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Testing a character on a punctured simply connected space

The space used to test a period may live in a different universe. We
compare on loops, pulling back the covering itself before extending.
-/

public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X T Y G : Type*} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace Y]
  [Group G] [MulAction G T] {p : T → X} {u : T → R} {L : FirstHomology X →+ R}

theorem IsCoverPeriod.pullback (hp : IsQuotientCoveringMap p G)
    (hl : IsCoverPeriod hp.isCoveringMap u L)
    (hu : ∀ g : G, ∃ r : R, ∀ t, u (g • t) = r + u t)
    [PathConnectedSpace Y] (f : C(Y, X)) :
    ∃ N : FirstHomology Y →+ R,
      IsCoverPeriod (isCoveringMap_pullback hp.isCoveringMap f.continuous)
        (fun z ↦ u z.val.1) N ∧
      ∀ y : Y, ∀ a : FundamentalGroup Y y,
        N (hurewicz y a).toAdd = L (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd := by
  let D := {z : T × Y // p z.1 = f z.2}
  let := pullbackCoverAction hp f
  let q : D → Y := fun z ↦ z.val.2
  let v : D → R := fun z ↦ u z.val.1
  have hq : IsQuotientCoveringMap q G := isQuotientCoveringMap_pullback hp f.continuous
  have hv : ∀ g : G, ∃ r : R, ∀ z, v (g • z) = r + v z := by
    intro g
    obtain ⟨r, hr⟩ := hu g
    exact ⟨r, fun z ↦ hr z.val.1⟩
  obtain ⟨N, hN, _⟩ := existsUnique_cover_period hq hv
  have he : IsCoverPeriod hq.isCoveringMap v N := hN
  refine ⟨N, he, ?_⟩
  intro y a
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha : FundamentalGroup.fromPath (.mk γ) = a := congrArg FundamentalGroup.fromPath hγ
  obtain ⟨d, hd⟩ := hq.surjective y
  obtain ⟨Γ, hΓ, _⟩ := hq.isCoveringMap.exists_path_lifts γ.toContinuousMap d
    (γ.source.trans hd.symm)
  let Λ : C(unitInterval, T) := ⟨fun t ↦ (Γ t).val.1,
    continuous_fst.comp (continuous_subtypeVal.comp Γ.continuous)⟩
  have hΛ : p ∘ Λ = γ.map f.continuous :=
    funext fun t ↦ (Γ t).property.trans (congrArg f (congrFun hΓ t))
  rw [← ha]
  exact (he.evaluate γ Γ hΓ).trans (hl.evaluate (γ.map f.continuous) Λ hΛ).symm

namespace HasPeriodPotential

universe w

theorem comp {A B : Type w} [TopologicalSpace A] [TopologicalSpace B]
    [PathConnectedSpace A] {M : FirstHomology B →+ R} (h : HasPeriodPotential M) (f : C(A, B)) :
    HasPeriodPotential (M.comp (FirstHomology.map f)) := by
  obtain ⟨T, _, G, _, _, p, hp, u, hl, hu⟩ := h
  let := pullbackCoverAction hp f
  obtain ⟨N, hN, he⟩ := hl.pullback hp hu f
  have heq : M.comp (FirstHomology.map f) = N := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    ext b
    obtain ⟨g, hg⟩ := (isAbelianization_hurewicz a).surjective (Multiplicative.ofAdd b)
    rw [← show (hurewicz a g).toAdd = b from congrArg Multiplicative.toAdd hg,
      AddMonoidHom.comp_apply, hurewicz_map, he]
  rw [heq]
  refine ⟨_, _, G, _, _, _, isQuotientCoveringMap_pullback hp f.continuous, _, hN, ?_⟩
  intro g
  obtain ⟨r, hr⟩ := hu g
  exact ⟨r, fun z ↦ hr z.val.1⟩

/-- A loop test near the missing points suffices when the ambient
parameter space is simply connected. -/
theorem zero_on_trace [SimplyConnectedSpace Y] {U : Set Y} [LocallyPathConnectedSpace U]
    (h : HasPeriodPotential L) (ho : IsOpen U) (ht : HasConnectedTrace U)
    (f : C(U, X))
    (hz : ∀ x ∉ U, ∃ V ∈ 𝓝 x, ∀ y : U, ∀ γ : Path y y, (∀ t, (γ t).val ∈ V) →
      L (hurewicz (f y) (.of (.mk (γ.map f.continuous)))).toAdd = 0)
    (y : U) (a : FundamentalGroup U y) :
    L (hurewicz (f y) (FundamentalGroup.map f y a)).toAdd = 0 := by
  obtain ⟨T, _, G, _, _, p, hp, u, hl, hu⟩ := h
  have := ht.pathConnected
  let := pullbackCoverAction hp f
  have hq := isQuotientCoveringMap_pullback hp f.continuous
  obtain ⟨N, hN, he⟩ := hl.pullback hp hu f
  have hv : ∀ g : G, ∃ r : R, ∀ z : {z : T × U // p z.1 = f z.2},
      u (g • z.val.1) = r + u z.val.1 := by
    intro g
    obtain ⟨r, hr⟩ := hu g
    exact ⟨r, fun z ↦ hr z.val.1⟩
  have hzero : LocallyZeroPeriod U N := by
    apply hN.locallyZero_of_complement hq.surjective ho
    intro x hx
    obtain ⟨V, hV, hh⟩ := hz x hx
    refine ⟨V, hV, fun z γ hγ ↦ ?_⟩
    rw [he]
    exact hh z γ hγ
  obtain ⟨M, hM⟩ := hN.exists_extension hq hv ht hzero
  have := subsingleton_firstHomology_of_simplyConnected Y
  rw [← he, ← hM, AddMonoidHom.comp_apply]
  exact (congrArg M (Subsingleton.elim _ 0)).trans (map_zero M)

end HasPeriodPotential

end ComplexGeometry
