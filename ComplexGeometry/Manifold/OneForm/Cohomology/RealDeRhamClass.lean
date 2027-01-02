module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.Complex.Orientation

/-!
# Classes of real closed forms

The class map sends closed real differential forms to real de Rham cohomology. It is surjective
and its kernel consists of the exact forms. `realDeRhamClassOfModel I X k` applies to a real manifold
with any model with corners `I`, and `realDeRhamClass E X k` is its case for a complex manifold.
Neither finite dimension, compactness nor separation is needed. The model and manifold may lie in any
universe.
-/

public noncomputable section

namespace ComplexGeometry

open TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

section Model

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 2 X]

/-- The real de Rham class of a closed real differential form on a real manifold with model `I`. On
a complex manifold `realDeRhamClass` is the same map, by `realDeRhamClass_eq_ofModel`. -/
@[expose] def realDeRhamClassOfModel (k : ℕ) :
    closedForms I X k →ₗ[ℝ] deRhamCohomology I X k :=
  deRhamCohomology.mk I k

/-- Every real de Rham class of a real manifold is represented by a closed real form. -/
theorem realDeRhamClassOfModel_surjective (k : ℕ) :
    Function.Surjective (realDeRhamClassOfModel I X k) :=
  deRhamCohomology.mk_surjective I k

/-- On a real manifold a closed real form has zero class exactly when it is exact. -/
theorem realDeRhamClassOfModel_eq_zero_iff (k : ℕ) (σ : closedForms I X k) :
    realDeRhamClassOfModel I X k σ = 0 ↔ σ.val ∈ exactForms I X k :=
  deRhamCohomology.mk_eq_zero_iff I k σ

/-- On a real manifold two closed real forms have the same class exactly when their difference is
exact. -/
theorem realDeRhamClassOfModel_eq_iff (k : ℕ) (σ τ : closedForms I X k) :
    realDeRhamClassOfModel I X k σ = realDeRhamClassOfModel I X k τ ↔
      σ.val - τ.val ∈ exactForms I X k :=
  deRhamCohomology.mk_eq_mk_iff I k σ τ

end Model

variable (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 2 X]

/-- The real de Rham class of a closed real differential form. -/
@[expose] def realDeRhamClass (k : ℕ) :
    closedForms 𝓘(ℝ, E) X k →ₗ[ℝ] deRhamCohomology 𝓘(ℝ, E) X k :=
  realDeRhamClassOfModel 𝓘(ℝ, E) X k

/-- The class map of a complex manifold is that of its underlying real manifold. -/
theorem realDeRhamClass_eq_ofModel (k : ℕ) :
    realDeRhamClass E X k = realDeRhamClassOfModel 𝓘(ℝ, E) X k := rfl

/-- Every real de Rham class is represented by a closed real form. -/
theorem realDeRhamClass_surjective (k : ℕ) :
    Function.Surjective (realDeRhamClass E X k) :=
  realDeRhamClassOfModel_surjective 𝓘(ℝ, E) X k

/-- A closed real form has zero class exactly when it is exact. -/
theorem realDeRhamClass_eq_zero_iff (k : ℕ) (σ : closedForms 𝓘(ℝ, E) X k) :
    realDeRhamClass E X k σ = 0 ↔ σ.val ∈ exactForms 𝓘(ℝ, E) X k :=
  realDeRhamClassOfModel_eq_zero_iff 𝓘(ℝ, E) X k σ

/-- Two closed real forms have the same class exactly when their difference is exact. -/
theorem realDeRhamClass_eq_iff (k : ℕ) (σ τ : closedForms 𝓘(ℝ, E) X k) :
    realDeRhamClass E X k σ = realDeRhamClass E X k τ ↔
      σ.val - τ.val ∈ exactForms 𝓘(ℝ, E) X k :=
  realDeRhamClassOfModel_eq_iff 𝓘(ℝ, E) X k σ τ

end ComplexGeometry
