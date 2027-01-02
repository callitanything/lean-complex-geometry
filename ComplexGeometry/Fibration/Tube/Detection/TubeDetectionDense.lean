module

import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantTubeEdge
public import ANNS.ChapterII.CechBaseSingular
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Propagation of single-fiber detection across a dense set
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
  [T2Space X] (p : C(X, B)) {P : Type} [AddCommGroup P]
  (J : InjectiveResolution (GX (TopCat.of X) P)) (hp : IsProperMap p)
  {U : Opens B} [ParacompactSpace ↥(Opens.comap p U)]

set_option backward.isDefEq.respectTransparency false in
include J hp in
theorem injective_pullConstant_of_dense {T : Set B} (hd : Dense T)
    (h : ∀ a : U, a.val ∈ T →
      Function.Injective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p a)) P 1))
    (b : U) :
    Function.Injective (BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p b)) P 1) := by
  intro x y hxy
  let s := constantTubeEdge p J U (x - y)
  have hb : constantValue p J hp b.val b.property s = 0 := by
    rw [show s = constantTubeEdge p J U (x - y) from rfl,
      constantValue_constantTubeEdge, map_sub, hxy, sub_self]
  obtain ⟨V, e, hbV, hs⟩ :=
    (constantValue_eq_zero_iff p J hp b.property s).mp hb
  obtain ⟨c, hcV, hcT⟩ := hd.inter_open_nonempty (V : Set B) V.isOpen ⟨b.val, hbV⟩
  have hcU : c ∈ U := e hcV
  have hz : constantValue p J hp c hcU s = 0 := by
    rw [← constantValue_res p J hp c e hcV s, hs, map_zero]
  have he : BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p (U := U) ⟨c, hcU⟩)) P 1
      (x - y) = 0 := by
    rw [← constantValue_constantTubeEdge p J U hp c hcU]
    exact hz
  apply (h ⟨c, hcU⟩ hcT)
  have he' := he
  rw [map_sub, sub_eq_zero] at he'
  exact he'

end DirectImage

end ComplexGeometry
