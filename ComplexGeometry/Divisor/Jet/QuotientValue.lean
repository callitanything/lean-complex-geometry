module

import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
public import ComplexGeometry.Manifold.Meromorphic.Field
public import ComplexGeometry.LineBundle.Meromorphic.MeromorphicQuotient

/-!
# Pointwise evaluation where the denominator is a unit
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms MeromorphicFunction

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x : M} {i : ι} {L : LineCocycle E M ι}
  {s t : L.sections}

variable (s t : L.sections) (ht : Dense {y | t.val y ≠ 0})

/-- The quotient admits a holomorphic lift where its denominator is a unit.
The value is computed by the two section coordinates in the same frame. -/
theorem exists_germ_meromorphicQuotient (h : t.val x ≠ 0) :
    ∃ a : holomorphicGerms E x,
      toFraction E x a = (meromorphicQuotient s t ht).val x ∧
      value a = s.val x / t.val x := by
  have hu : IsUnit (sectionGerm t x) :=
    (holomorphicGerms.isUnit_iff _).mpr (by rwa [value_sectionGerm])
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hu
  have he : sectionGerm s x * b * sectionGerm t x = sectionGerm s x := by
    rw [mul_assoc, mul_comm b, hb, mul_one]
  refine ⟨sectionGerm s x * b, ?_, ?_⟩
  · rw [meromorphicQuotient_apply, eq_div_iff
      (toFraction_eq_zero_iff.not.mpr (sectionGerm_ne_zero_of_dense ht x)), ← map_mul, he]
  · rw [eq_div_iff h, ← value_sectionGerm t x, ← map_mul, he, value_sectionGerm]

@[simp] theorem meromorphicQuotient_eq_zero_iff :
    meromorphicQuotient s t ht = 0 ↔ s = 0 := by
  simpa only [map_zero, zero_smul] using
    (meromorphicQuotient_eq_constant_iff (s := s) ht 0)

theorem meromorphicQuotient_inv [ConnectedSpace M] (hs : Dense {y | s.val y ≠ 0}) :
    (meromorphicQuotient s t ht)⁻¹ = meromorphicQuotient t s hs := by
  apply Subtype.ext
  funext x
  change meromorphicFunctions.germ E x (meromorphicQuotient s t ht)⁻¹ = _
  rw [map_inv₀, meromorphicFunctions.germ_apply, meromorphicQuotient_apply,
    meromorphicQuotient_apply, inv_div]

end LineCocycle

end ComplexGeometry
