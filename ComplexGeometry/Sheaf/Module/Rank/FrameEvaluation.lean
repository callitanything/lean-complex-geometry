module

public import ComplexGeometry.Fibration.IntegralFrame.Basic

/-!
# An integral frame gives surjective evaluation at each point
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

theorem IsIntegralFrame.surjective_value {s t : integralFirstSections p U}
    (h : IsIntegralFrame p hp s t) (a : U) :
    Function.Surjective (integralFirstValue p hp a.val a.property) := by
  intro x
  obtain ⟨m, n, hm⟩ := (h a).exists_coords x
  refine ⟨m • s + n • t, ?_⟩
  simpa only [map_add, map_zsmul] using hm

end ComplexGeometry
