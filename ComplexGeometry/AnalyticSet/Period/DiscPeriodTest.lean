module

public import ComplexGeometry.Topology.Period.Extension.SimpleTrace
public import ComplexGeometry.Topology.Period.Cocycle.ProductPeriod
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlasPeriod

/-!
# A local extension test by punctured discs
-/

@[expose] public section

open Function Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X E I : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}

/-- The period vanishes on the image of each loop in each holomorphic
punctured disc. This formulation permits different universes. -/
def ZeroOnPuncturedDiscs (C : ModelWithCorners ℂ E I) (L : FirstHomology X →+ R) : Prop :=
  ∀ f : C(UpperDisc.disc, X), ContMDiff 𝓘(ℂ, ℂ) C ∞ f →
    ∀ x : UpperDisc.disc, ∀ a : FundamentalGroup UpperDisc.disc x,
      L (hurewicz (f x) (FundamentalGroup.map f x a)).toAdd = 0

theorem UpperAtlas.hasPeriodPotential [PathConnectedSpace X] (D : UpperAtlas C X) :
    HasPeriodPotential D.logPeriod :=
  ⟨D.Total, inferInstance, RealUpperAffine, inferInstance, inferInstance, D.proj, D.quotient,
    D.potential, D.isCoverPeriod, fun g ↦ ⟨_, D.potential_smul g⟩⟩

theorem UpperAtlas.zeroOnPuncturedDiscs [PathConnectedSpace X] (D : UpperAtlas C X) :
    ZeroOnPuncturedDiscs C D.logPeriod := D.logPeriod_zero_disc_loop

theorem ZeroOnPuncturedDiscs.period_zero {L : FirstHomology X →+ R}
    (h : ZeroOnPuncturedDiscs C L) {B : Type*} [TopologicalSpace B] [SimplyConnectedSpace B]
    {V : Set X} (e : UpperDisc.disc × B ≃ₜ V)
    (he : ∀ b, ContMDiff 𝓘(ℂ, ℂ) C ∞ (fun z ↦ (e (z, b)).val)) :
    ∀ x : X, ∀ γ : Path x x, (∀ s, γ s ∈ V) → L (hurewicz x (.of (.mk γ))).toAdd = 0 :=
  period_zero_of_product e L (fun b ↦ h _ (he b))

theorem UpperAtlas.exists_extension {U : Opens X} [PathConnectedSpace X]
    [LocallyPathConnectedSpace U] [PathConnectedSpace U] (D : UpperAtlas C U)
    (ht : HasConnectedTrace (U : Set X)) (hz : LocallyZeroPeriod (U : Set X) D.logPeriod) :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧ M.comp (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = D.logPeriod :=
  D.hasPeriodPotential.exists_extension ht hz

end ComplexGeometry
