module

public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge

/-!
# Local detection from injectivity on a basis of tubes
-/

public section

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
  (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P))
  {U : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext
attribute [local instance] paracompact_open

variable (hp : IsProperMap p)
  (hd : ∀ (a : U) (W : Opens B), a.val ∈ W → ∃ V : Opens B, a.val ∈ V ∧ V ≤ W ∧
    ∀ b : V, Function.Injective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p b)) P 1))

include hd

/-- Over a neighborhood chosen for the section, vanishing at any one
point gives vanishing on that neighborhood. -/
theorem exists_detection_of_tubes (s : S (constantImage p P 1).obj U) (a : U) :
    ∃ (V : Opens B) (e : V ≤ U), a.val ∈ V ∧ ∀ (b : B) (hb : b ∈ V),
      constantValue p J hp b (e hb) s = 0 → res _ e s = 0 := by
  obtain ⟨W, w, ha, z, hz⟩ := exists_local_project p J s a.val a.property
  obtain ⟨V, hv, v, hi⟩ := hd a W ha
  let e : V ≤ U := v.trans w
  let z' := res _ (show Opens.comap p V ≤ Opens.comap p W from fun _ hx ↦ v hx) z
  have hz' : project p J V z' = res _ e s := by
    rw [project_res p J v, hz, res_res]
  refine ⟨V, e, hv, ?_⟩
  intro b hb hzero
  let : ParacompactSpace ↥(p ⁻¹' (V : Set B)) := paracompact_open (Opens.comap p V)
  have hval : BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := V) ⟨b, hb⟩)) P 1
      (openClass J (Opens.comap p V) z') = 0 := by
    rw [← constantValue_constantTubeEdge p J V hp b hb, constantTubeEdge_openClass, hz', constantValue_res]
    exact hzero
  have hclass : openClass J (Opens.comap p V) z' = 0 := by
    apply hi ⟨b, hb⟩
    exact hval.trans (map_zero (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := V) ⟨b, hb⟩)) P 1)).symm
  rw [← hz', ← constantTubeEdge_openClass, hclass, map_zero]

end DirectImage

end ComplexGeometry
