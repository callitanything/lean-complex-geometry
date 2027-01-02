module

public import ComplexGeometry.Sheaf.Period.Integral.IntegralFirstSections
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge

/-!
# Local realization of integral sections by classes on tubes
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

open DirectImage

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

theorem exists_local_integralClass (s : integralFirstSections p U) (b : U) :
    ∃ (V : Opens B) (e : V ≤ U), b.val ∈ V ∧
      ∃ α : Hs (GX (TopCat.of (Opens.comap p V)) ℤ) 1,
        ∀ a : V, BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p a)) ℤ 1 α =
          integralFirstValue p hp a.val (e a.property) s := by
  let J := injectiveResolution (GX (TopCat.of X) ℤ)
  obtain ⟨V, e, hb, z, hz⟩ := exists_local_project p J s b.val b.property
  refine ⟨V, e, hb, openClass J (Opens.comap p V) z, ?_⟩
  intro a
  let : LocallyCompactSpace ↥(Opens.comap p V) := (Opens.comap p V).isOpen.locallyCompactSpace
  let : ParacompactSpace ↥(Opens.comap p V) := inferInstance
  have hv := constantValue_constantTubeEdge p J V hp a.val a.property (openClass J (Opens.comap p V) z)
  rw [constantTubeEdge_openClass, hz] at hv
  exact hv.symm.trans (integralFirstValue_restrict p hp e a.val a.property s)

end ComplexGeometry
