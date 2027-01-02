module

import ComplexGeometry.Divisor.Equation.CoprimeDivisors
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import ComplexGeometry.Manifold.Germ.GermCoordinates
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import ComplexGeometry.LineBundle.Stalk.LineStalk
import ComplexGeometry.Divisor.Equation.LocalDivisibility
import ComplexGeometry.Manifold.Germ.AnalyticChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Divisibility of sections can be tested after a common positive power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open holomorphicGerms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : L.sections} {t : A.sections} {v : B.sections}

theorem dividesSection_iff_dvd_sectionGerm (hs : Dense {x | s.val x ≠ 0}) :
    DividesSection s t ↔ ∀ x, sectionGerm s x ∣ sectionGerm t x := by
  refine ⟨fun h ↦ h.dvd_sectionGerm,fun h ↦ dividesSection_of_local hs ?_⟩
  intro x
  obtain ⟨r,hr⟩ := h x
  obtain ⟨g,hg,rfl⟩ := exists_rep r
  rw [mul_comm] at hr
  refine ⟨g,eventually_contMDiffAt_scalar hg,?_⟩
  exact (ofFun_eq_iff (A.mem_sections_iff_at_index.mp t.property x)
    (hg.mul (L.mem_sections_iff_at_index.mp s.property x))).mp hr

/-- Divisibility includes multiplicities at every point. Factoriality
of the local rings permits cancellation of the common exponent. -/
theorem dividesSection_pow_iff_of_dense (hs : Dense {x | s.val x ≠ 0})
    {m : ℕ} (hm : 0 < m) :
    DividesSection (L.powSection s m) (A.powSection t m) ↔ DividesSection s t := by
  have hd : Dense {x | (L.powSection s m).val x ≠ 0} :=
    hs.mono (fun _ hx ↦ pow_ne_zero m hx)
  rw [dividesSection_iff_dvd_sectionGerm hd,dividesSection_iff_dvd_sectionGerm hs]
  simp only [sectionGerm_powSection,UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hm.ne']

end ComplexGeometry.LineCocycle
