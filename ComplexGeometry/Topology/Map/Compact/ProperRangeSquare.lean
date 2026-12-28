module

public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness onto the image in a commutative square
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

theorem isProperMap_rangeFactorization_of_square {X Y A B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A] [TopologicalSpace B]
    [T2Space Y] {q : X → Y} {g : Y → B} {p : X → A} {f : A → B}
    (hq : Continuous q) (hg : Continuous g) (hp : IsProperMap p)
    (hf : IsProperMap (Set.rangeFactorization f)) (he : g ∘ q = f ∘ p) :
    IsProperMap (Set.rangeFactorization q) := by
  let k : Set.range q → Set.range f := fun y ↦ ⟨g y.val, by
    obtain ⟨x, hx⟩ := y.property
    refine ⟨p x, ?_⟩
    rw [← hx]
    exact (congrFun he x).symm⟩
  have hk : Continuous k := (hg.comp continuous_subtypeVal).subtype_mk _
  have heq : k ∘ Set.rangeFactorization q = Set.rangeFactorization f ∘ p := by
    funext x
    apply Subtype.ext
    exact congrFun he x
  apply isProperMap_of_comp_of_t2 hq.rangeFactorization hk
  rw [heq]
  exact hf.comp hp

end ComplexGeometry
