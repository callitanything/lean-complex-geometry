module

public import ComplexGeometry.Surface.Inoue.Period.LocalUpperPeriod
public import ComplexGeometry.Surface.Inoue.Upper.Family.PatchRestriction
public import ComplexGeometry.Surface.Inoue.Upper.LogPeriod
import ComplexGeometry.Manifold.Chart.SimplyConnectedChart

/-!
# Connectivity and comparison with the periods on each open set
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I} {π : C(X, B)}

open Filter InouePlane
open scoped Topology

namespace IsLocallyUpperFamily

variable (h : IsLocallyUpperFamily C π)

include h

theorem surjective : Surjective π := by
  intro b
  obtain ⟨P, hb⟩ := h b
  exact ⟨_, P.over (base, ⟨b, hb⟩)⟩

theorem joined_near (b : B) :
    ∃ U : Opens B, b ∈ U ∧ ∀ x y, π x ∈ U → π y ∈ U → Joined x y := by
  obtain ⟨P, hb⟩ := h b
  obtain ⟨V, hb', hv, hv'⟩ := exists_simplyConnected_open P.base.isOpen hb
  refine ⟨V, hb', fun x y hx hy ↦ ?_⟩
  obtain ⟨z, rfl⟩ := P.onto_includeBase (V := V) hv x hx
  obtain ⟨t, rfl⟩ := P.onto_includeBase (V := V) hv y hy
  exact (PathConnectedSpace.joined z t).map (P.restrict (V := V) hv).chart.contMDiff.continuous

theorem pathConnected [ConnectedSpace B] : PathConnectedSpace X := by
  obtain ⟨s, hs⟩ := h.surjective.hasRightInverse
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  refine ⟨⟨s b⟩, fun x y ↦ ?_⟩
  have h₀ (z : X) : Joined z (s (π z)) := by
    obtain ⟨U, hu, hj⟩ := h.joined_near (π z)
    exact hj _ _ hu (by rwa [hs (π z)])
  let f : B → Prop := fun t ↦ Joined x (s t)
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    obtain ⟨U, hu, hj⟩ := h.joined_near t
    filter_upwards [U.isOpen.mem_nhds hu] with w hw
    have ht : Joined (s t) (s w) := hj _ _ (by rwa [hs t]) (by rwa [hs w])
    exact propext ⟨fun h' ↦ Joined.trans h' ht.symm, fun h' ↦ Joined.trans h' ht⟩
  have he : f (π x) = f (π y) :=
    hf.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  exact Joined.trans (he ▸ (show f (π x) from h₀ x) : f (π y)) (h₀ y).symm

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B] [PathConnectedSpace X]

theorem restrict_logPeriod (P : UpperPatch C π) [SimplyConnectedSpace P.base]
    [LocallyPathConnectedSpace P.base] :
    h.logPeriod.comp (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(P.region, X))) =
        P.isUpperFamilyCover.logPeriod := by
  have := P.isUpperFamilyCover.onto.pathConnectedSpace P.isUpperFamilyCover.covering.continuous
  let i : C(P.region, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty (InouePlane × P.base))
  ext t
  obtain ⟨a, ha⟩ := (isAbelianization_hurewicz (P.cover z)).surjective (.ofAdd t)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha' : FundamentalGroup.fromPath (.mk γ) = a := congrArg FundamentalGroup.fromPath hγ
  have ht : (hurewicz (P.cover z) (.of (.mk γ))).toAdd = t :=
    congrArg Multiplicative.toAdd ((congrArg (hurewicz (P.cover z)) ha').trans ha)
  obtain ⟨Γ, hΓ, _⟩ :=
    P.isUpperFamilyCover.covering.exists_path_lifts γ.toContinuousMap z γ.source
  have he : P.p ∘ Γ = γ.map i.continuous := funext fun t ↦ congrArg i (congrFun hΓ t)
  rw [← ht, AddMonoidHom.comp_apply, hurewicz_map, P.isUpperFamilyCover.isCoverPeriod.evaluate γ Γ hΓ]
  exact h.evaluate_patch P (γ.map i.continuous) Γ he

end IsLocallyUpperFamily

end ComplexGeometry
