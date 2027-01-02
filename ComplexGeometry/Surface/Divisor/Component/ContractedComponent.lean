module

public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Local injectivity and contracted components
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

/-- If a map contracts a whole component, local injectivity fails at
each point of that component, including its singular points. -/
theorem IsCompactDivisor.component_subset_of_contracts
    (D : IsCompactDivisor s) (d : finrank ℂ E = 2) (C : ↥(divisorComponents s))
    {S : Set X} (hS : ∀ x ∉ S, ∃ U ∈ 𝓝 x, InjOn f U)
    {p : Y} (hp : C.val ⊆ f ⁻¹' {p}) : C.val ⊆ S := by
  let N := D.normalization C d
  intro x hx
  obtain ⟨z,rfl⟩ := N.isNormalization.exists_point hx
  by_contra hn
  obtain ⟨U,hU,hi⟩ := hS _ hn
  have : (𝓝[≠] z).NeBot := nhdsNE_neBot_curve z
  have he := (N.holomorphic z).continuousAt.eventually (eventually_mem_set.mpr hU)
  obtain ⟨w,hw,hw'⟩ := ((N.isNormalization.eventually_ne z).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  have eq (t : N.Source) : f (N.map t) = p := hp (N.mem t)
  exact hw (hi hw' (mem_of_mem_nhds hU) ((eq w).trans (eq z).symm))

end ComplexGeometry.LineCocycle
