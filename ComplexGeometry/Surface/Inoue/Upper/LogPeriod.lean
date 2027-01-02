module

public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyPeriod
import ComplexGeometry.Topology.Period.Character.CoverPeriod
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
import ComplexGeometry.Topology.Homotopy.SimplyConnectedProduct

/-!
# The intrinsic real character of the first homology of a covered family
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.IsUpperFamilyCover

open InouePlane

variable {B E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace I]
  {C : ModelWithCorners ℂ E I} [IsManifold 𝓘(ℂ, ℂ) ∞ B] [SimplyConnectedSpace B]
  [LocallyPathConnectedSpace B]

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace I X]
  {π : X → B} {p q : InouePlane × B → X} (hp : IsUpperFamilyCover C π p)

theorem existsUnique_logPeriod :
    ∃! L : FirstHomology X →+ ℝ, IsCoverPeriod hp.covering logHeight L := by
  have := hp.onto.pathConnectedSpace hp.covering.continuous
  let := simplyConnectedSpace_prod InouePlane B
  exact existsUnique_cover_period (isQuotientCoveringMap_deck hp.covering hp.onto) hp.logHeight_deck

def logPeriod : FirstHomology X →+ ℝ := hp.existsUnique_logPeriod.choose

theorem isCoverPeriod : IsCoverPeriod hp.covering logHeight hp.logPeriod :=
  hp.existsUnique_logPeriod.choose_spec.1

theorem logPeriod_eq (hq : IsUpperFamilyCover C π q) : hp.logPeriod = hq.logPeriod :=
  hp.periods_eq hq hp.isCoverPeriod hq.isCoverPeriod

theorem logPeriod_positive_on_fiber (b : B) :
    ∃ a : FirstHomology (π ⁻¹' {b}), 0 < hp.logPeriod (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(π ⁻¹' {b}, X)) a) :=
  hp.period_positive_on_fiber hp.isCoverPeriod b

theorem logPeriod_ne_zero : hp.logPeriod ≠ 0 := by
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨a, ha⟩ := hp.logPeriod_positive_on_fiber b
  intro h
  rw [h, AddMonoidHom.zero_apply] at ha
  exact lt_irrefl _ ha

theorem logPeriod_zero_disc_loop (f : C(UpperDisc.disc, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f)
    (x : UpperDisc.disc) (a : FundamentalGroup UpperDisc.disc x) :
    hp.logPeriod (hurewicz (f x) (FundamentalGroup.map f x a)).toAdd = 0 :=
  hp.period_zero_disc_loop hp.isCoverPeriod f hf x a

end

theorem logPeriod_zero_disc {X : Type} [TopologicalSpace X] [ChartedSpace I X]
    {π : X → B} {p : InouePlane × B → X} (hp : IsUpperFamilyCover C π p)
    (f : C(UpperDisc.disc, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f) :
    hp.logPeriod.comp (FirstHomology.map f) = 0 := by
  obtain ⟨G, hg, he, hi⟩ := hp.disc_lift_constant_height hf
  exact hp.isCoverPeriod.pullback_zero UpperDisc.covering UpperDisc.onto f hg he hi

end ComplexGeometry.IsUpperFamilyCover
