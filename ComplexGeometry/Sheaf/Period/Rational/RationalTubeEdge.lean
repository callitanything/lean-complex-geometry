module

public import ComplexGeometry.Sheaf.Period.Rational.RationalSections
public import ComplexGeometry.Topology.FiberBundle.Parallel.ParallelExtension

/-!
# From a rational class over an open set to a section of the derived direct image
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

set_option backward.isDefEq.respectTransparency false

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext
attribute [local instance] paracompact_open

theorem exists_tubeEdge (U : Opens B) :
    ∃ f : RationalCohomology ↥(p ⁻¹' (U : Set B)) 1 →+ rationalFirstSections p U,
      ∀ z : S (firstCycles J).obj (Opens.comap p U),
        f (tubeClass p J U z) = project p J U z := by
  classical
  have hsurj : Function.Surjective (tubeClass p J U) :=
    surjective_rationalOpenClass J (locallyContractible_open (Opens.comap p U))
  obtain ⟨r, hr⟩ := hsurj.hasRightInverse
  have hk : (tubeClass p J U).ker ≤ (project p J U).ker := by
    intro z hz
    change tubeClass p J U z = 0 at hz
    change project p J U z = 0
    obtain ⟨q, hq⟩ := (rationalOpenClass_eq_zero_iff J
      (locallyContractible_open (Opens.comap p U)) z).mp hz
    rw [← hq, project_boundary]
  refine ⟨(tubeClass p J U).liftOfRightInverseAux r hr (project p J U) hk, ?_⟩
  intro z
  exact AddMonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ z

/-- The local edge map in degree one, using the chosen resolution. -/
def tubeEdge (U : Opens B) :
    RationalCohomology ↥(p ⁻¹' (U : Set B)) 1 →+ rationalFirstSections p U :=
  (exists_tubeEdge p J U).choose

theorem tubeEdge_tubeClass (U : Opens B)
    (z : S (firstCycles J).obj (Opens.comap p U)) :
    tubeEdge p J U (tubeClass p J U z) = project p J U z := by
  exact (exists_tubeEdge p J U).choose_spec z

theorem rationalFiberValues_tubeEdge (U : Opens B)
    (α : RationalCohomology ↥(p ⁻¹' (U : Set B)) 1) :
    (rationalFiberValues p J U (tubeEdge p J U α)).val = restrictToFibers p U 1 α := by
  obtain ⟨z, rfl⟩ := (surjective_rationalOpenClass J
    (locallyContractible_open (Opens.comap p U))) α
  funext a
  change rationalValue p J a (tubeEdge p J U (tubeClass p J U z)) =
    RationalCohomology.pullback (inclusionInTube p a) 1 (tubeClass p J U z)
  rw [tubeEdge_tubeClass, rationalValue_project]
  rfl

theorem tubeEdge_res (e : V ≤ U) (α : RationalCohomology ↥(p ⁻¹' (U : Set B)) 1) :
    rationalFirstRestrict p e (tubeEdge p J U α) =
      tubeEdge p J V (RationalCohomology.pullback
        (ContinuousMap.inclusion (Set.preimage_mono (f := p)
          (show (V : Set B) ⊆ (U : Set B) from e))) 1 α) := by
  obtain ⟨z, rfl⟩ := (surjective_rationalOpenClass J
    (locallyContractible_open (Opens.comap p U))) α
  change rationalFirstRestrict p e (tubeEdge p J U (tubeClass p J U z)) =
    tubeEdge p J V (RationalCohomology.pullback
      (ContinuousMap.inclusion (Set.preimage_mono (f := p)
        (show (V : Set B) ⊆ (U : Set B) from e))) 1 (tubeClass p J U z))
  rw [tubeEdge_tubeClass]
  change rationalFirstRestrict p e (project p J U z) =
    tubeEdge p J V (RationalCohomology.pullback
      (ContinuousMap.inclusion (Set.preimage_mono (f := p)
        (show (V : Set B) ⊆ (U : Set B) from e))) 1
          (rationalOpenClass J (locallyContractible_open (Opens.comap p U)) z))
  have hh := rationalOpenClass_res J (locallyContractible_open (Opens.comap p U))
    (locallyContractible_open (Opens.comap p V))
    (show Opens.comap p V ≤ Opens.comap p U from fun _ hx ↦ e hx) z
  change tubeClass p J V (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ hx ↦ e hx) z) =
    RationalCohomology.pullback (ContinuousMap.inclusion (Set.preimage_mono (f := p)
      (show (V : Set B) ⊆ (U : Set B) from e))) 1 (tubeClass p J U z) at hh
  change rationalFirstRestrict p e (project p J U z) =
    tubeEdge p J V (RationalCohomology.pullback
      (ContinuousMap.inclusion (Set.preimage_mono (f := p)
        (show (V : Set B) ⊆ (U : Set B) from e))) 1 (tubeClass p J U z))
  calc
    _ = project p J V (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ hx ↦ e hx) z) :=
      (project_res p J e z).symm
    _ = tubeEdge p J V (tubeClass p J V
      (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ hx ↦ e hx) z)) :=
      (tubeEdge_tubeClass p J V _).symm
    _ = _ := congrArg (tubeEdge p J V) hh

end DirectImage

end ComplexGeometry
