module

import ComplexGeometry.Surface.Divisor.Component.ContractedComponent
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.AnalyticSet.Component.ContainedComponents
import ComplexGeometry.Surface.Divisor.Component.ComponentProperness

/-!
# Finiteness of contracted values for fibers cut out by two sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X]
variable {ι κ : Type*} {H : LineCocycle E X ι} {s : H.sections}
  {Y : Type*} {f : X → Y}

/-- Every infinite fiber contains a whole component of the compact
divisor outside which the map is locally injective. -/
theorem exists_component_of_infinite_fiber
    (d : finrank ℂ E = 2) {J : LineCocycle E X κ} {j : J.sections}
    (D : IsCompactDivisor j)
    (hinj : ∀ x, j.val x ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U)
    (heq : ∀ y : Y, ∃ s t : H.sections, IsCompactDivisor s ∧ f ⁻¹' {y} = commonZeros s t)
    {y : Y} (hy : (f ⁻¹' {y}).Infinite) :
    ∃ C : ↥(divisorComponents j), C.val ⊆ f ⁻¹' {y} := by
  obtain ⟨s,t,A,hst⟩ := heq y
  rw [hst,Set.Infinite,A.finite_commonZeros_iff d] at hy
  push Not at hy
  obtain ⟨C,hC⟩ := hy
  have hf : C.val ⊆ f ⁻¹' {y} := by
    rw [hst]
    exact fun x hx ↦ ⟨IsCompactDivisor.component_zero C hx,hC x hx⟩
  have hc : C.val ⊆ {x | j.val x = 0} :=
    A.component_subset_of_contracts d C hinj hf
  exact ⟨⟨C.val,D.hypersurface.mem_components_of_irreducible
    (A.component C) C.property.1.1 hc⟩,hf⟩

theorem finite_infinite_fibers_of_equations
    (d : finrank ℂ E = 2) {J : LineCocycle E X κ} {j : J.sections}
    (D : IsCompactDivisor j)
    (hinj : ∀ x, j.val x ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U)
    (heq : ∀ y : Y, ∃ s t : H.sections, IsCompactDivisor s ∧ f ⁻¹' {y} = commonZeros s t) :
    {y | (f ⁻¹' {y}).Infinite}.Finite := by
  classical
  have : Finite ↥(divisorComponents j) := D.finite.to_subtype
  let pt : ↥(divisorComponents j) → X := fun C ↦ C.property.1.1.nonempty.choose
  apply (Set.finite_range (f ∘ pt)).subset
  intro y hy
  obtain ⟨C,hC⟩ := exists_component_of_infinite_fiber d D hinj heq hy
  exact ⟨C,hC C.property.1.1.nonempty.choose_spec⟩

end ComplexGeometry.LineCocycle
