module

import ComplexGeometry.Topology.FiberBundle.Exact.VerticalInjection
import ComplexGeometry.Topology.FiberBundle.Restriction.NestedTube
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeCohomology

/-!
# Injectivity for a larger tube from the kernel of the inclusion of a smaller tube
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace

variable {M B : Type} [TopologicalSpace M] [TopologicalSpace B]
  (p : C(M, B)) {U W : Opens B} (e : W ≤ U) (a : W)

theorem injective_inclusionInTube_of_projection
    (hi : Injective (RationalHomology.map (inclusionInTube p a) 1))
    (hk : let V := Opens.comap (ContinuousMap.subtypeVal (U : Set B)) W
          let q := p.restrictPreimage U
          ∃ u : RationalHomology ↥(q ⁻¹' (V : Set U)) 1,
            LinearMap.ker (RationalHomology.map (ContinuousMap.subtypeVal (q ⁻¹' (V : Set U))) 1) =
              Submodule.span ℚ {u} ∧
            RationalHomology.map (q.restrictPreimage V) 1 u ≠ 0) :
    Injective (RationalHomology.map (inclusionInTube p (U := U) ⟨a.val, e a.property⟩) 1) := by
  obtain ⟨i, hi', he, hp⟩ := exists_vertical_lift_of_injective_inclusionInTube p e a hi
  obtain ⟨u, hu, hproj⟩ := hk
  have hh := RationalHomology.injective_vertical_comp hi' hu hproj _ hp
  simpa only [he] using hh

end ComplexGeometry
