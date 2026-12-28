module

public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeRestrict
public import ComplexGeometry.Fibration.Tube.Integral.IntegralTubeValues

/-!
# Preserving a prescribed multiple on a smaller tube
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
  (p : C(X, B)) {U V : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

variable [T2Space X] (hp : IsProperMap p)
  [ParacompactSpace ↥(Opens.comap p U)] {W : Opens B}
  [ParacompactSpace ↥(Opens.comap p W)]

include hp in
theorem integralTubeEdge_restrict_multiple (i : W ≤ U) (n : ℕ)
    (x : integralTubeClasses p U) (s : integralFirstSections p V)
    (hx : integralFirstRestrict p (inf_le_left : U ⊓ V ≤ U) (integralTubeEdge p U x) =
      n • integralFirstRestrict p (inf_le_right : U ⊓ V ≤ V) s) :
    integralFirstRestrict p (inf_le_left : W ⊓ V ≤ W)
        (integralTubeEdge p W (integralTubeRestrict p i x)) =
      n • integralFirstRestrict p (inf_le_right : W ⊓ V ≤ V) s := by
  apply integralFirstValue_ext p hp
  intro b hb
  have hb' : b ∈ U ⊓ V := ⟨i hb.1, hb.2⟩
  have he := congrArg (integralFirstValue p hp b hb') hx
  rw [integralFirstValue_restrict, map_nsmul, integralFirstValue_restrict] at he
  rw [integralFirstValue_restrict, map_nsmul, integralFirstValue_restrict,
    integralTubeEdge_integralTubeRestrict p hp i x, integralFirstValue_restrict]
  exact he

end ComplexGeometry
