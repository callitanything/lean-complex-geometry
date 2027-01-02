module

import ComplexGeometry.Algebra.AlternatingForm.NormalSwap
public import ComplexGeometry.Fibration.Residue.Trace.ResidueAdjunction
import ComplexGeometry.Fibration.RegularFiber.FiberDifferential
import ComplexGeometry.LineBundle.Morphism.CompositionDifferential

/-!
# Residues at the intersections of a smooth fiber with a horizontal divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : C → M} {b : B} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hc : ∀ x, p (i x) = b)
  (hdi : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))
  (hdp : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i x)))
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]
  [IsManifold 𝓘(ℂ) ∞ C] [IsManifold 𝓘(ℂ) ∞ D] in
include hp hi hc hdi hdp hj hz hdj hds e in
/-- Comparison in the preferred coordinates on both curves. A regular
value of the horizontal map gives simple zeros of the equation on
the fiber. -/
theorem fiberJacobian_div_sectionDifferential {x : C} {y : D} (hxy : i x = j y)
    (ht : modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0) :
    sectionDifferential (L.pullbackSections hi s) x 1 ≠ 0 ∧
    fiberJacobian e i p x / sectionDifferential (L.pullbackSections hi s) x 1 =
      -normalDeterminant e (modelDifferential ℂ E j y) (sectionDifferential s (j y)) /
        modelDifferential ℂ ℂ (p ∘ j) y 1 := by
  have hcomp : modelDifferential ℂ ℂ (p ∘ j) y 1 =
      modelDifferential E ℂ p (j y) (modelDifferential ℂ E j y 1) :=
    DFunLike.congr_fun (mfderiv_comp y (hp.contMDiffAt.mdifferentiableAt (by simp))
      (hj.contMDiffAt.mdifferentiableAt (by simp))) (1 : ℂ)
  have hpu := modelDifferential_comp_of_constant hi hp hc x
  have hpx : Surjective (modelDifferential E ℂ p (i x)) := hdp x
  have hix : Injective (modelDifferential ℂ E i x) := hdi x
  have hjy : Injective (modelDifferential ℂ E j y) := hdj y
  have hsw := sectionDifferential_comp_eq_zero s hj hz y
  rw [hxy] at hpu hpx
  rw [hcomp] at ht
  rw [sectionDifferential_pullback, fiberJacobian, hcomp, hxy]
  exact ⟨transverse_swap e hix hpx hpu hjy (hds y) hsw ht,
    normalDeterminant_div_swap e hix hpx hpu hjy (hds y) hsw ht⟩

theorem fiber_residue_eq_horizontal (η : (canonicalLine E M).sections)
    (v : (L.pullback hj).sections) {x : C} {y : D} (hxy : i x = j y)
    (ht : modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0) :
    (fiberOneForm e hp hi hc hdi hdp η).val x * v.val y /
        sectionDifferential (L.pullbackSections hi s) x 1 =
      (residueForm e s hj hz hdj hds η v).val y / modelDifferential ℂ ℂ (p ∘ j) y 1 := by
  have he := (fiberJacobian_div_sectionDifferential e hp hi hc hdi hdp s hj hz hdj hds hxy ht).2
  rw [fiberOneForm_apply, residueForm_apply, hxy]
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination η.val (j y) * v.val y * he

end LineCocycle

end ComplexGeometry
