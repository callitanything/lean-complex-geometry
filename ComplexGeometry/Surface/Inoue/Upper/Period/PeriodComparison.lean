module

import ComplexGeometry.Surface.Inoue.Upper.Period.RestrictionPeriod
import ComplexGeometry.Topology.Betti.BettiCharacter
public import ComplexGeometry.Surface.Inoue.Period.LocalUpperPeriod
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyOpen
public import ComplexGeometry.Surface.Inoue.Upper.LogPeriod

/-!
# Comparison with a global presentation and positivity of the first Betti number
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

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B]

theorem IsLocallyUpperFamily.firstBettiNumber_pos [ConnectedSpace B]
    (h : IsLocallyUpperFamily C π) : 0 < firstBettiNumber X := by
  have := h.pathConnected
  exact firstBettiNumber_pos_of_character h.logPeriod_ne_zero

namespace IsUpperFamilyCover

variable {ρ : X → B} {p : InouePlane × B → X} (hp : IsUpperFamilyCover C ρ p)

theorem isCoverPeriod_local [PathConnectedSpace X] :
    IsCoverPeriod hp.covering logHeight hp.isLocallyUpperFamily.logPeriod := by
  let j : InouePlane × B → InouePlane × hp.fullPatch.base :=
    fun z ↦ (z.1, ⟨z.2, trivial⟩)
  have hj : Continuous j := continuous_fst.prodMk (continuous_snd.subtype_mk _)
  intro x e a
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha : FundamentalGroup.fromPath (.mk γ) = a := congrArg FundamentalGroup.fromPath hγ
  obtain ⟨Γ, hΓ, h₀⟩ := hp.covering.exists_path_lifts γ.toContinuousMap e.val
    (γ.source.trans e.property.symm)
  let F : C(unitInterval, InouePlane × hp.fullPatch.base) := ⟨j ∘ Γ, hj.comp Γ.continuous⟩
  have he : hp.fullPatch.p ∘ F = γ := hΓ
  rw [← ha]
  have hm : (hp.covering.monodromy (.mk γ) e).val = Γ 1 :=
    hp.covering.monodromy_eq_apply_one (e := e) hΓ h₀
  change _ = logHeight (hp.covering.monodromy (.mk γ) e).val - logHeight e.val
  rw [hm]
  have ht := hp.isLocallyUpperFamily.evaluate_patch hp.fullPatch γ F he
  change _ = logHeight (Γ 1) - logHeight (Γ 0) at ht
  rwa [h₀] at ht

theorem logPeriod_eq_local [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    [PathConnectedSpace X] : hp.logPeriod = hp.isLocallyUpperFamily.logPeriod :=
  (hp.existsUnique_logPeriod.unique hp.isCoverPeriod hp.isCoverPeriod_local)

end IsUpperFamilyCover

end ComplexGeometry
