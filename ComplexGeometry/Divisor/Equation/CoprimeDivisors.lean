module

import ComplexGeometry.Surface.Divisor.Component.ComponentProperness
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import ComplexGeometry.Divisor.Reduced.ReducedDivision
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor

/-!
# Relatively prime germs have no common divisor component
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open holomorphicGerms

namespace LineCocycle

variable {E M : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x : M} {i : ι} {L : LineCocycle E M ι}
  {s t : L.sections}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem DividesSection.dvd_sectionGerm {K : LineCocycle E M κ} {p : K.sections}
    (h : DividesSection s p) (x : M) : sectionGerm s x ∣ sectionGerm p x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨sectionGerm a x, sectionGerm_mapSections a s x⟩

variable {K : LineCocycle E M κ} {p : K.sections}

/-- At a point on a common component its reduced equation would be a
common nonunit divisor of the two germs. -/
theorem IsCompactDivisor.exists_ne_zero_on_component_of_isRelPrime
    (D : IsCompactDivisor s) (h : ∀ x, IsRelPrime (sectionGerm s x) (sectionGerm p x))
    (j : ↥(divisorComponents s)) : ∃ x ∈ j.val, p.val x ≠ 0 := by
  by_contra! hz
  have hr := (D.component j).isReduced_reducedSection
  have hs := (hr.dividesSection_iff (t := s)).mpr fun _ hx ↦ IsCompactDivisor.component_zero j hx
  have hp := (hr.dividesSection_iff (t := p)).mpr hz
  obtain ⟨x, hx⟩ := (IsCompactDivisor.irreducible j).nonempty
  have hu := h x (hs.dvd_sectionGerm x) (hp.dvd_sectionGerm x)
  apply (holomorphicGerms.isUnit_iff _).mp hu
  rw [value_sectionGerm]
  exact (hr.eq_zero_iff x).mpr hx

theorem IsCompactDivisor.finite_commonZeros_of_isRelPrime [T2Space M]
    (D : IsCompactDivisor s) (d : Module.finrank ℂ E = 2)
    (h : ∀ x, IsRelPrime (sectionGerm s x) (sectionGerm p x)) :
    (commonZeros s p).Finite :=
  (D.finite_commonZeros_iff d).mpr (D.exists_ne_zero_on_component_of_isRelPrime h)

end LineCocycle

end ComplexGeometry
