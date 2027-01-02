module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation

/-!
# Classes of real closed forms

The class map sends closed real differential forms on a complex manifold to real de Rham
cohomology. It is surjective and its kernel consists of the exact forms. Neither finite
dimension, compactness nor separation is needed. The model and manifold may lie in any universe.
-/

public noncomputable section

namespace ComplexGeometry

open TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 2 X]

/-- The real de Rham class of a closed real differential form. -/
@[expose] def realDeRhamClass (k : ℕ) :
    closedForms 𝓘(ℝ, E) X k →ₗ[ℝ] deRhamCohomology 𝓘(ℝ, E) X k :=
  deRhamCohomology.mk 𝓘(ℝ, E) k

/-- Every real de Rham class is represented by a closed real form. -/
theorem realDeRhamClass_surjective (k : ℕ) :
    Function.Surjective (realDeRhamClass E X k) :=
  deRhamCohomology.mk_surjective 𝓘(ℝ, E) k

/-- A closed real form has zero class exactly when it is exact. -/
theorem realDeRhamClass_eq_zero_iff (k : ℕ) (σ : closedForms 𝓘(ℝ, E) X k) :
    realDeRhamClass E X k σ = 0 ↔ σ.val ∈ exactForms 𝓘(ℝ, E) X k :=
  deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ, E) k σ

/-- Two closed real forms have the same class exactly when their difference is exact. -/
theorem realDeRhamClass_eq_iff (k : ℕ) (σ τ : closedForms 𝓘(ℝ, E) X k) :
    realDeRhamClass E X k σ = realDeRhamClass E X k τ ↔
      σ.val - τ.val ∈ exactForms 𝓘(ℝ, E) X k :=
  deRhamCohomology.mk_eq_mk_iff 𝓘(ℝ, E) k σ τ

end ComplexGeometry
