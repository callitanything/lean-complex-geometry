module

import ComplexGeometry.Topology.Map.Compact.ProperRangeSquare
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Properness onto the image after an embedding
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

theorem isProperMap_rangeFactorization_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    {p : X → Y} {e : Y → Z} (hp : IsProperMap p) (he : Topology.IsEmbedding e) :
    IsProperMap (Set.rangeFactorization (e ∘ p)) := by
  have he' : Topology.IsEmbedding (Set.rangeFactorization e) := by
    apply (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).mp
    exact he
  have hproper : IsProperMap (Set.rangeFactorization e) :=
    (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he', Set.rangeFactorization_surjective⟩).isProperMap
  apply isProperMap_rangeFactorization_of_square (he.continuous.comp hp.continuous)
    continuous_id hp hproper
  rfl

end ComplexGeometry
