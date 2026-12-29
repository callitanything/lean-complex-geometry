module

public import ComplexGeometry.LineBundle.Morphism.TwoGenerators
public import ComplexGeometry.LineBundle.Meromorphic.PencilMap
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# The line of a pencil as the pullback of the hyperplane line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open RiemannSphere

open scoped RiemannSphere

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  (s t : L.sections) (h : commonZeros s t = ∅)

/-- In the affine chart the two linear forms are the coordinate and
the constant one. At infinity their values are one and zero. -/
theorem existsUnique_pencilMap_iso :
    let hp := contMDiff_pencilMap s t h
    ∃! e : L.Iso (hyperplane.pullback hp),
      e.sectionsEquiv s = hyperplane.pullbackSections hp (linearForm 1 0) ∧
      e.sectionsEquiv t = hyperplane.pullbackSections hp (linearForm 0 1) := by
  apply existsUnique_iso_of_two_generators
  · intro x
    exact or_iff_not_imp_right.mpr fun h' ↦ numerator_ne_zero_of_denominator_zero s t h
      (not_not.mp h')
  · intro x
    rw [pullbackSections_apply,pullbackSections_apply]
    by_cases ht : t.val x = 0
    · rw [(pencilMap_eq_infinity_iff s t h).mpr ht]
      simp
    rw [pencilMap_finite s t h ht]
    simp
  · intro x
    rw [pullbackSections_apply,pullbackSections_apply]
    by_cases ht : t.val x = 0
    · rw [(pencilMap_eq_infinity_iff s t h).mpr ht]
      simp [ht]
    rw [pencilMap_finite s t h ht]
    simp [mul_div_cancel₀ _ ht]

end ComplexGeometry.LineCocycle
