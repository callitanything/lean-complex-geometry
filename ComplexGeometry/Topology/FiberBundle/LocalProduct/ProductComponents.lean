module

public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
import ComplexGeometry.Topology.Cohomology.Linear.HomologyPoints
public import ComplexGeometry.Topology.Cohomology.Rational.RationalHomologyMap

/-!
# Restriction to the components of a product chart
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B F K : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace K] {p : C(X, B)} {U V W : Set B}

/-- In degree zero, even a restriction to a disconnected subset of the chart
base induces an injection if the model fiber is path connected. -/
theorem FiberProductChart.injective_projection_zero [PathConnectedSpace F]
    (t : FiberProductChart p U F) (hw : W ⊆ U) :
    Injective (RationalHomology.map (p.restrictPreimage W) 0) := by
  classical
  let w₀ : F := Classical.choice (inferInstance : Nonempty F)
  let u : C(↥W, ↥U) := ContinuousMap.inclusion hw
  have hs (b : ↥W) : p (t.slice (u b) w₀).val ∈ W := by
    rw [t.proj_slice]
    exact b.property
  let s : C(↥W, ↥(p ⁻¹' W)) :=
    ⟨fun b ↦ ⟨(t.slice (u b) w₀).val, hs b⟩,
      (continuous_subtypeVal.comp
        (t.e.symm.continuous.comp (u.continuous.prodMk continuous_const))).subtype_mk hs⟩
  apply RationalHomology.injective_map_zero_of_joined (p.restrictPreimage W) s
  intro x
  let xu : ↥(p ⁻¹' U) := ⟨x.val, hw x.property⟩
  let b : ↥W := (p.restrictPreimage W) x
  have hj (w : F) : p (t.slice (u b) w).val ∈ W := by
    rw [t.proj_slice]
    exact b.property
  let j : C(F, ↥(p ⁻¹' W)) :=
    ⟨fun w ↦ ⟨(t.slice (u b) w).val, hj w⟩,
      (continuous_subtypeVal.comp (t.slice (u b)).continuous).subtype_mk hj⟩
  have he : j (t.coord xu) = x := by
    apply Subtype.ext
    change (t.slice (u b) (t.coord xu)).val = x.val
    exact congrArg Subtype.val (t.slice_coord (u b) xu rfl)
  refine ⟨((PathConnectedSpace.somePath w₀ (t.coord xu)).map j.continuous).cast ?_ he.symm⟩
  rfl

end ComplexGeometry
