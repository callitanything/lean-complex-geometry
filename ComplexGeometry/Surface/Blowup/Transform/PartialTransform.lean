module

import ComplexGeometry.Divisor.Equation.PowerDivisibility
import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import ComplexGeometry.LineBundle.Meromorphic.PullbackSections
import ComplexGeometry.Divisor.Residual.CancelSectionGerm
import ComplexGeometry.LineBundle.Section.FiniteMultiplicity
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Division by any admissible exceptional power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X]
  (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

/-- Divide by only part of the exceptional multiplicity. This makes
it possible to divide two sections by exactly the same power. -/
theorem exists_partial_transform (hs : Dense {x | s.val x ≠ 0})
    {m : ℕ} (hm : m ≤ (L.multiplicityAt s a).toNat) :
    ∃ u : (transformLine e a L m).sections,
      Dense {x | u.val x ≠ 0} ∧ ∀ p, u.val p = 0 → s.val (blowdown e a p) = 0 := by
  let A := exceptionalLine e a
  let v := exceptionalSection e a
  have hd : Dense {p | v.val p ≠ 0} := (isDefiningSection_exceptional e a).dense_ne_zero
  have hv : DividesSection (A.powSection v m)
      (A.powSection v (L.multiplicityAt s a).toNat) := by
    apply (dividesSection_iff_dvd_sectionGerm (dense_powSection hd _)).mpr
    intro p
    rw [sectionGerm_powSection,sectionGerm_powSection]
    exact pow_dvd_pow _ hm
  obtain ⟨u,hu,_⟩ := exists_quotient e a s (multiplicityAt_ne_top_of_dense hs a)
  obtain ⟨w,hw⟩ := hv.trans (show DividesSection _ (totalTransform e a s) from ⟨u,hu⟩)
  have ht : Dense {p | (totalTransform e a s).val p ≠ 0} :=
    dense_nonzero_pullbackSections (contMDiff_blowdown e a) s hs (surjective_blowdown e a)
  refine ⟨w,(dense_nonzero_factors hw ht).2,fun p hp ↦ ?_⟩
  change (totalTransform e a s).val p = 0
  rw [← hw,Hom.mapSections_apply,hp,zero_mul]

end ComplexGeometry.PointBlowup
