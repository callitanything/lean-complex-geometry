module

public import ComplexGeometry.Sheaf.Period.Rational.RationalOpenClass
public import Mathlib.Topology.Homotopy.LocallyContractible
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Passing from cycles on a tube to their restrictions on fibers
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

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [StronglyLocallyContractibleSpace X]
  (p : C(X, B)) (J : InjectiveResolution (GX (TopCat.of X) ℚ))
  {U V : Opens B}

omit [StronglyLocallyContractibleSpace X] in
theorem paracompact_open (D : Opens X) : ParacompactSpace ↥D := by
  let : LocallyCompactSpace ↥D := D.isOpen.locallyCompactSpace
  infer_instance

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem locallyContractible_open (D : Opens X) : LocallyContractibleSpace ↥D := by
  let : StronglyLocallyContractibleSpace ↥D := D.isOpen.stronglyLocallyContractibleSpace
  exact StronglyLocallyContractibleSpace.locallyContractible

attribute [local instance] paracompact_open

abbrev tubeClass (U : Opens B) :
    S (firstCycles J).obj (Opens.comap p U) →+
      RationalCohomology ↥(p ⁻¹' (U : Set B)) 1 :=
  rationalOpenClass J (locallyContractible_open (Opens.comap p U))

abbrev cycleAt (a : U) :
    S (firstCycles J).obj (Opens.comap p U) →+
      RationalCohomology ↥(p ⁻¹' {a.val}) 1 :=
  (RationalCohomology.pullback (inclusionInTube p a) 1).toAddMonoidHom.comp (tubeClass p J U)

theorem cycleAt_res (e : V ≤ U) (a : V) (z : S (firstCycles J).obj (Opens.comap p U)) :
    cycleAt p J a (res _ (show Opens.comap p V ≤ Opens.comap p U from fun _ h ↦ e h) z) =
      cycleAt p J (U := U) ⟨a.val, e a.property⟩ z := by
  change RationalCohomology.pullback (inclusionInTube p a) 1
    (rationalOpenClass J (locallyContractible_open (Opens.comap p V)) (res _ _ z)) = _
  rw [rationalOpenClass_res J (locallyContractible_open (Opens.comap p U))
    (locallyContractible_open (Opens.comap p V))]
  change RationalCohomology.pullback (inclusionInTube p a) 1
    (RationalCohomology.pullback (ContinuousMap.inclusion
      (show (p ⁻¹' (V : Set B)) ⊆ (p ⁻¹' (U : Set B)) from fun _ h ↦ e h)) 1
      (tubeClass p J U z)) =
    RationalCohomology.pullback (inclusionInTube p (U := U) ⟨a.val, e a.property⟩) 1
      (tubeClass p J U z)
  rw [RationalCohomology.pullback_comp_apply]
  rfl

end DirectImage

end ComplexGeometry
