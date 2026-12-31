module

public import ComplexGeometry.Fibration.Section.FiberDimension

/-!
# Dimension of the section space of one regular fiber

Only the differential on the chosen fiber enters the definition.
The same family may have singular fibers elsewhere.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F D ι M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × D)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)

def regularFiberSectionDimension (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) : ℕ :=
  let A := regularFiberAtlas e hp b hd
  letI := A.chartedSpace
  letI := A.isManifold
  Module.finrank ℂ (L.pullback A.contMDiff_val).sections

theorem regularFiberSectionDimension_eq (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    regularFiberSectionDimension e hp L b (fun x _ ↦ hd x) = fiberSectionDimension e hp hd L b := by
  rfl

theorem regularFiberSectionDimension_canonical (m : ℤ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    regularFiberSectionDimension e hp ((canonicalLine E M).power m) b hd =
      (let A := regularFiberAtlas e hp b hd
       letI := A.chartedSpace
       letI := A.isManifold
       Module.finrank ℂ (canonicalPower F ↥(p ⁻¹' {b}) m)) := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  exact ((regularFiberAdjunction e hp b hd).power m).finrank_eq

end ComplexGeometry
