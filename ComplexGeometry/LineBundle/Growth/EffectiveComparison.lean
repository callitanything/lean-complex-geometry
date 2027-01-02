module

import ComplexGeometry.Divisor.Equation.PowerDivisibility
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
public import ComplexGeometry.LineBundle.Morphism.Divisibility
import ComplexGeometry.Divisor.Equation.CoprimeDivisors
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Comparing dimensions of twisted powers along an effective difference
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
variable [ConnectedSpace M]

theorem Hom.finrank_tensor_le {a : L.Hom K} (ha : a ≠ 0)
    {ν : Type*} (B : LineCocycle E M ν) :
    finrank ℂ (B.tensor L).sections ≤ finrank ℂ (B.tensor K).sections := by
  have := (B.tensor K).finiteDimensional_sections
  have h : a.tensorLeft B ≠ 0 := by
    intro he
    have he' := congrArg Subtype.val he
    exact ha (Subtype.ext he')
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (a.tensorLeft B).mapSections.restrictScalars ℂ) (Hom.mapSections_injective h)

theorem DividesSection.finrank_tensor_power_le (h : DividesSection s t)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    {ν : Type*} (B : LineCocycle E M ν) (n : ℕ) :
    finrank ℂ (B.tensor (L.power n)).sections ≤ finrank ℂ (B.tensor (K.power n)).sections := by
  have hd : DividesSection (L.powSection s n) (K.powSection t n) := by
    rw [dividesSection_iff_dvd_sectionGerm (dense_powSection hs n)]
    intro x
    rw [sectionGerm_powSection, sectionGerm_powSection]
    exact pow_dvd_pow_of_dvd (h.dvd_sectionGerm x) n
  obtain ⟨a, ha⟩ := hd
  apply Hom.finrank_tensor_le (a := a) _ B
  obtain ⟨x, hx⟩ := (dense_nonzero_factors ha (dense_powSection ht n)).2.nonempty
  intro hz
  exact hx (by rw [hz]; rfl)

end ComplexGeometry.LineCocycle
