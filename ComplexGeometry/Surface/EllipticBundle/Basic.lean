module

public import ComplexGeometry.Torus.TranslationProjection
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient

/-!
# Elliptic bundles over elliptic curves

The base and the typical fiber are complex lines modulo full lattices.
The criterion below constructs actual holomorphic local trivializations
from a description of the fibers of a map out of the complex plane squared.
-/

@[expose] public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

/-- Existence of a holomorphic elliptic fiber bundle over an elliptic curve. -/
def HasEllipticBundle : Prop :=
  ∃ (B F : Submodule ℤ ℂ) (_ : DiscreteTopology B) (_ : DiscreteTopology F),
    IsZLattice ℝ B ∧ IsZLattice ℝ F ∧
      ∃ f : Y → AddAction.orbitRel.Quotient B ℂ,
        IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient F ℂ) f

variable {E Y}

theorem hasEllipticBundle_of_periods (B F : Submodule ℤ ℂ)
    [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ B] [IsZLattice ℝ F]
    {P : ℂ × ℂ → Y} (hP : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ P)
    (hs : Surjective P) (hh : ∀ x y, P x = P y → x.1 - y.1 ∈ B)
    (hi : ∀ v ∈ B, Periodic (sliceImage P) v)
    (hk : ∀ u z w, P (u, z) = P (u, w) ↔ z - w ∈ F) :
    HasEllipticBundle E Y := by
  have he (u v : ℂ) (h : translationProjection B u = translationProjection B v) :
      sliceImage P u = sliceImage P v := by
    simpa only [add_sub_cancel] using hi (u - v) ((translationProjection_eq_iff B).mp h) v
  obtain ⟨f, hf, _⟩ := exists_holomorphicFiberBundle_of_product hP hs
    (isLocalDiffeomorph_translationProjection B) Quotient.mk_surjective
    (isLocalDiffeomorph_translationProjection F) Quotient.mk_surjective
    (fun x y h ↦ (translationProjection_eq_iff B).mpr (hh x y h)) he
    (fun u z w ↦ (hk u z w).trans (translationProjection_eq_iff F).symm)
  exact ⟨B, F, inferInstance, inferInstance, inferInstance, inferInstance, f, hf⟩

end ComplexGeometry
