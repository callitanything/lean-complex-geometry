module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import ComplexGeometry.Analysis.Lattice.Affine.AffineLatticeMap
public import ComplexGeometry.Torus.TranslationProjection
public import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
public import Mathlib.Analysis.Convex.Contractible

/-!
# Affine lifts of holomorphic maps between translation quotients
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (K : Submodule ℤ F) [DiscreteTopology K]

theorem exists_affine_torus_lift
    {p : AddAction.orbitRel.Quotient L E → AddAction.orbitRel.Quotient K F}
    (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p) :
    ∃ (A : E →L[ℂ] F) (b : F), (∀ v ∈ L, A v ∈ K) ∧
      ∀ x, p (translationProjection L x) = translationProjection K (A x + b) := by
  obtain ⟨y, hy⟩ := (show Surjective (translationProjection K) from Quotient.mk_surjective)
    (p (translationProjection L 0))
  have hcomp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (p ∘ translationProjection L) :=
    hp.comp (isLocalDiffeomorph_translationProjection L).contMDiff
  obtain ⟨g, ⟨hg, _, hge⟩, _⟩ := existsUnique_contMDiff_lift
    (isCoveringMap_translationProjection K) (isLocalDiffeomorph_translationProjection K) hcomp hy
  have hdiff (v : E) (hv : v ∈ L) (z : E) : g (z + v) - g z ∈ K := by
    apply (translationProjection_eq_iff K).mp
    change (translationProjection K ∘ g) (z + v) = (translationProjection K ∘ g) z
    rw [hge]
    exact congrArg p (periodic_translationProjection L hv z)
  obtain ⟨ha, hA⟩ := affine_of_lattice_differences L K (contMDiff_iff_contDiff.mp hg) hdiff
  refine ⟨fderiv ℂ g 0, g 0, hA, ?_⟩
  intro x
  have hx := congrFun hge x
  change translationProjection K (g x) = p (translationProjection L x) at hx
  rw [ha x] at hx
  exact hx.symm

end ComplexGeometry
