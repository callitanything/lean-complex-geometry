module

import ComplexGeometry.Fibration.Tube.Detection.TubeDetectionBasis
public import ComplexGeometry.Fibration.Tube.Comparison.ProperFiber
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology
import ComplexGeometry.Fibration.Tube.Comparison.TubeCycle
import ComplexGeometry.Sheaf.Constant.Restriction.ConstantGluing
import ComplexGeometry.Fibration.Tube.Detection.ConstantRegular

/-!
# Propagation of vanishing through a connected open set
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

theorem injective_constantValue_of_tubes [PreconnectedSpace U] (a : U) :
    Function.Injective (constantValue p J hp a.val a.property) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have hl : IsLocallyConstant (fun b : U ↦ constantValue p J hp b.val b.property s = 0) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    obtain ⟨V, e, hx, hv⟩ := exists_detection_of_tubes p J hp hd s x
    filter_upwards [(V.isOpen.preimage continuous_subtypeVal).mem_nhds hx] with y hy
    apply propext
    constructor
    · intro hy0
      have hz := hv y.val hy hy0
      rw [← constantValue_res p J hp x.val e hx s, hz, map_zero]
    · intro hx0
      have hz := hv x.val hx hx0
      rw [← constantValue_res p J hp y.val e hy s, hz, map_zero]
  apply constantValue_ext p J hp
  intro b hb
  have he := hl.apply_eq_of_preconnectedSpace (⟨b, hb⟩ : U) a
  have hz : constantValue p J hp b hb s = 0 := he.mpr hs
  simpa only [map_zero] using hz

end DirectImage

end ComplexGeometry
