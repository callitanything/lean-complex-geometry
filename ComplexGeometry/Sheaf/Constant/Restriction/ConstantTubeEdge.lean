module

public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# The degree-one edge map for constant coefficients on an open tube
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
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (U : Opens B) [T2Space X] [ParacompactSpace ↥(Opens.comap p U)]

theorem exists_constantTubeEdge :
    ∃ f : Hs (GX (TopCat.of (Opens.comap p U)) P) 1 →+ S (constantImage p P 1).obj U,
      ∀ z : S (firstCycles J).obj (Opens.comap p U),
        f (openClass J (Opens.comap p U) z) = project p J U z := by
  classical
  have hsurj : Function.Surjective (openClass J (Opens.comap p U)) := surjective_openClass J _
  obtain ⟨r, hr⟩ := hsurj.hasRightInverse
  have hk : (openClass J (Opens.comap p U)).ker ≤ (project p J U).ker := by
    intro z hz
    change openClass J (Opens.comap p U) z = 0 at hz
    change project p J U z = 0
    obtain ⟨q, hq⟩ := (openClass_eq_zero_iff J (Opens.comap p U) z).mp hz
    rw [← hq, project_boundary]
  refine ⟨(openClass J (Opens.comap p U)).liftOfRightInverseAux r hr (project p J U) hk, ?_⟩
  intro z
  exact AddMonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ z

def constantTubeEdge :
    Hs (GX (TopCat.of (Opens.comap p U)) P) 1 →+ S (constantImage p P 1).obj U :=
  (exists_constantTubeEdge p J U).choose

theorem constantTubeEdge_openClass (z : S (firstCycles J).obj (Opens.comap p U)) :
    constantTubeEdge p J U (openClass J (Opens.comap p U) z) = project p J U z := by
  exact (exists_constantTubeEdge p J U).choose_spec z

theorem constantValue_constantTubeEdge (hp : IsProperMap p) (b : B) (hb : b ∈ U)
    (x : Hs (GX (TopCat.of (Opens.comap p U)) P) 1) :
    constantValue p J hp b hb (constantTubeEdge p J U x) =
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := U) ⟨b, hb⟩)) P 1 x := by
  obtain ⟨z, rfl⟩ := (surjective_openClass J (Opens.comap p U)) x
  have h₁ := constantTubeEdge_openClass p J U z
  have h₂ := constantValue_project p J hp b hb z
  have h₃ := pullConstant_openClass J
    (TopCat.ofHom (inclusionInTube p (U := U) ⟨b, hb⟩)) z
  change BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := U) ⟨b, hb⟩)) P 1
    (openClass J (Opens.comap p U) z) = constantCycle p J b hb z at h₃
  exact (congrArg (constantValue p J hp b hb) h₁).trans (h₂.trans h₃.symm)

end DirectImage

end ComplexGeometry
