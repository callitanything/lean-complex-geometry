module

import ComplexGeometry.Fibration.Evaluation.Ratio.TransportRatio
import ComplexGeometry.Divisor.Weight.WholeFiber
public import ComplexGeometry.Divisor.Weight.WeightedOrder

/-!
# Reading multiplicities from the isomorphism class of a section

Each component is tested on a transverse arc missing the other components.
The comparison fixes the component sections, but may change the target line.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] {ι : J → Type*}
  {L : ∀ j, LineCocycle E M (ι j)} {s : ∀ j, (L j).sections}
  {m a : J → ℕ} {A : LineCocycle E M κ} {u : A.sections}
  {ν : Type*} {N : LineCocycle E M ν} {v : N.sections}

theorem Presents.eq_weights_of_iso (hu : Presents L s m u) (hv : Presents L s a v)
    (ht : HasTransverseArcs L s) (φ : A.Iso N) (h : φ.sectionsEquiv u = v) :
    m = a := by
  have hu' : Presents L s m v := by
    rw [← h]
    exact hu.map_iso φ
  apply le_antisymm
  · exact (hu'.dividesSection_iff hv ht).mp (DividesSection.refl v)
  · exact (hv.dividesSection_iff hu' ht).mp (DividesSection.refl v)

end ComplexGeometry.LineCocycle
