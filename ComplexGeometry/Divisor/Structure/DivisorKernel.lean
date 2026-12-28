module

public import ComplexGeometry.Divisor.DefiningSection.DefiningRestriction
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.Divisor.DefiningSection.DefiningDivision

/-!
# Multiplication by a transverse section on arbitrary open sets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {K : LineCocycle E M κ} {s : L.sections} {S : Set M}

theorem mem_range_contractSection_iff_dividesSection {U : Opens M} (t : K.sectionsOn U) :
    (∃ a : (L.homLine K).sectionsOn U, (contractSection s K).mapOn U a = t) ↔
      DividesSection (L.toOpen U s) t := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a, (contractSection_mapOn s K U a).symm.trans ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a, (contractSection_mapOn s K U a).trans ha⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem IsDefiningSection.mem_range_contractSection_iff (e : E ≃ₗ[ℂ] F × ℂ)
    (h : IsDefiningSection s S) {U : Opens M} (t : K.sectionsOn U) :
    (∃ a : (L.homLine K).sectionsOn U, (contractSection s K).mapOn U a = t) ↔
      ∀ x : U, x.val ∈ S → t.val x = 0 := by
  rw [mem_range_contractSection_iff_dividesSection, (h.toOpen U).dividesSection_iff e]
  rfl

end LineCocycle

end ComplexGeometry
