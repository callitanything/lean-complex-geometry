module

public import ComplexGeometry.Fibration.Residue.Trace.OpenResidueForm
public import ComplexGeometry.Fibration.Residue.Trace.ResidueSwap

/-!
# Fibre residues of principal parts defined over a smaller open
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

/-- Compare an open principal part with the fibre differential without
changing the ambient charts. -/
theorem fibre_residue_eq_horizontalOn (η : (canonicalLine E M).sections) (U : Opens M)
    (v : (L.pullback hj).sectionsOn (fibreTube hj.continuous U))
    {x : C} {y : fibreTube hj.continuous U} (hxy : i x = j y.val)
    (ht : modelDifferential ℂ ℂ (p ∘ j) y.val 1 ≠ 0) :
    (fibreOneForm e hp hi hc hdi hdp η).val x * v.val y /
        sectionDifferential (L.pullbackSections hi s) x 1 =
      (residueFormOn e s hj hz hdj hds U ((canonicalLine E M).toOpen U η) v).val y /
        modelDifferential ℂ ℂ (p ∘ j) y.val 1 := by
  have he := (fibreJacobian_div_sectionDifferential e hp hi hc hdi hdp s hj hz hdj hds hxy ht).2
  rw [fibreOneForm_apply,residueFormOn_apply,toOpen_apply,hxy]
  change _ = -(normalDeterminant e (modelDifferential ℂ E j y.val)
    (sectionDifferential s (j y.val)) * (η.val (j y.val) * v.val y)) / _
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination η.val (j y.val) * v.val y * he

end LineCocycle

end ComplexGeometry
