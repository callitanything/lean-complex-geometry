module

public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeEdge

/-!
# Equality on the regular part by evaluation on the original fibres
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
  [T2Space X]
  (p : C(X, B)) (hp : IsProperMap p) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable [ParacompactSpace ↥(Opens.comap p U)]

theorem integralTubeEdge_restrict_iff
    (x : integralTubeClasses p U) (s : integralFirstSections p V) :
    integralFirstRestrict p (show U ⊓ V ≤ U from inf_le_left) (integralTubeEdge p U x) =
      integralFirstRestrict p (show U ⊓ V ≤ V from inf_le_right) s ↔
    ∀ (a : U) (ha : a.val ∈ V),
      BaseMap.pullConstant (TopCat.ofHom (inclusionInTube p a)) ℤ 1 x =
        integralFirstValue p hp a.val ha s := by
  constructor
  · intro h a ha
    have hb : a.val ∈ U ⊓ V := ⟨a.property, ha⟩
    have he := congrArg (integralFirstValue p hp a.val hb) h
    rw [integralFirstValue_restrict, integralFirstValue_restrict,
      integralFirstValue_integralTubeEdge] at he
    exact he
  · intro h
    apply integralFirstValue_ext p hp
    intro b hb
    have he := h ⟨b, hb.1⟩ hb.2
    rw [integralFirstValue_restrict, integralFirstValue_restrict]
    exact (integralFirstValue_integralTubeEdge p hp U ⟨b, hb.1⟩ x).trans he

end ComplexGeometry
