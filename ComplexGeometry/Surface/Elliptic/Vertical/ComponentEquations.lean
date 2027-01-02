module

public import ComplexGeometry.Surface.Elliptic.Vertical.PrimitiveExcess
import ComplexGeometry.AnalyticSet.Equation.ReducedRegularPoint
import ComplexGeometry.AnalyticSet.Arc.TransverseOrder

/-!
# Primitive and excess equations in the same component frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsCompactDivisor

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s)

/-- Use the preferred frame at a fixed point for each reduced equation. -/
def componentEquation (x : X) (i : ↥(divisorComponents s)) : X → ℂ :=
  (D.equations.line i).coeff (D.equations.sectionAt i).val ((D.equations.line i).indexAt x)

theorem componentEquation_holomorphic (x : X) (i : ↥(divisorComponents s)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (D.componentEquation x i) x :=
  (D.equations.line i).mem_sections_iff_at_index.mp (D.equations.sectionAt i).property x

theorem componentEquation_zero_iff (x : X) (i : ↥(divisorComponents s)) :
    D.componentEquation x i x = 0 ↔ x ∈ i.val := by
  rw [componentEquation,coeff_indexAt]
  exact (D.equations.reduced i).eq_zero_iff x

theorem exists_simple_componentEquation {x : X}
    (hx : x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}) :
    ∃ i, D.componentEquation x i x = 0 ∧ (∀ j, j ≠ i → D.componentEquation x j x ≠ 0) ∧
      Surjective (modelDifferential E ℂ (D.componentEquation x i) x) := by
  obtain ⟨i,hi⟩ := D.exists_component hx.1
  obtain ⟨c,rfl,hc⟩ := mem_regularLocus_iff_exists_transverseArc.mp hx
  obtain ⟨hci,ho⟩ := (D.hypersurface.transverse_iff_of_mem_component i.property hi).mp hc
  exact ⟨i,(D.componentEquation_zero_iff _ _).mpr hi,
    fun j hj h ↦ ho j.val j.property (fun e ↦ hj (Subtype.ext e))
      ((D.componentEquation_zero_iff _ _).mp h),
    (D.equations.reduced i _ _ ((D.equations.line i).mem_domain _)).surjective_of_mem_regularLocus
      hci.mem_regularLocus⟩

variable [Fintype ↥(divisorComponents s)]

theorem excess_coeff (x y : X) :
    D.excessLine.coeff D.excessSection.val (D.excessLine.indexAt x) y =
      ∏ i, D.componentEquation x i y ^ D.primitiveExcess i :=
  coeff_weightedTensor D.equations.line D.equations.sectionAt D.primitiveExcess _ _

theorem primitive_coeff (x y : X) :
    D.primitiveLine.coeff D.primitiveSection.val (D.primitiveLine.indexAt x) y =
      ∏ i, D.componentEquation x i y ^ (D.primitiveExcess i + 1) := by
  simp only [D.primitiveExcess_succ]
  exact coeff_weightedTensor D.equations.line D.equations.sectionAt D.primitiveWeight _ _

end ComplexGeometry.LineCocycle.IsCompactDivisor
