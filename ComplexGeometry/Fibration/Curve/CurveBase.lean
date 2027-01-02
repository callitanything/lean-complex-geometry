module

import ComplexGeometry.Curve.Topology.CurveBetti
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstCohomology
import ComplexGeometry.Fibration.Curve.CurveFiberPaths
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
import ComplexGeometry.Curve.Topology.CurveHomology
import ComplexGeometry.Topology.Homology.DegreeOne.HomologySurjection

/-!
# The base of a fibration with small first Betti number

Connected regular fibers suffice. We give one form for a closed map
and a second for a second countable total space. In particular a
compact total space with first Betti number zero or one forces a
compact base to be the Riemann sphere.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped ENat RiemannSphere

theorem nonempty_diffeomorph_sphere_of_surjective_firstHomology {X B : Type}
    [TopologicalSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [CompactSpace B] [T2Space B] [ConnectedSpace B]
    {f : C(X, B)} (hf : Surjective (FirstHomology.map f)) (hx : firstBettiNumber X < 2) :
    Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  apply (curveGenus_eq_zero_iff_sphere B).mp
  have hb := (firstBettiNumber_le_of_surjective_firstHomology hf).trans_lt hx
  rw [firstBettiNumber_eq_two_mul_curveGenus] at hb
  by_contra hg
  have hn : 2 ≤ 2 * curveGenus B := by omega
  have he : (2 : ℕ∞) ≤ ((2 * curveGenus B : ℕ) : ℕ∞) := by exact_mod_cast hn
  exact (not_le_of_gt hb) he

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hconn : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
      IsPreconnected (p ⁻¹' {b}))

include hp hs hconn

theorem injective_firstCohomology_map_curve_of_isClosedMap (hc : IsClosedMap p)
    (A : Type) [AddCommGroup A] :
    Injective (FirstCohomology.map A (⟨p, hp.continuous⟩ : C(X, B))) := by
  exact FirstCohomology.injective_map A
    (surjective_firstHomology_map_curve_of_isClosedMap hp hs hconn hc)

theorem injective_firstCohomology_map_curve [SecondCountableTopology X]
    (A : Type) [AddCommGroup A] :
    Injective (FirstCohomology.map A (⟨p, hp.continuous⟩ : C(X, B))) := by
  exact FirstCohomology.injective_map A
    (surjective_firstHomology_map_curve hp hs hconn)

theorem nonempty_diffeomorph_sphere_of_isClosedMap [CompactSpace B] (hc : IsClosedMap p)
    (hx : firstBettiNumber X < 2) :
    Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  let : ConnectedSpace B := hs.connectedSpace hp.continuous
  exact nonempty_diffeomorph_sphere_of_surjective_firstHomology
    (surjective_firstHomology_map_curve_of_isClosedMap hp hs hconn hc) hx

theorem nonempty_diffeomorph_sphere_of_regular_fibers [CompactSpace B] [SecondCountableTopology X]
    (hx : firstBettiNumber X < 2) :
    Nonempty (B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ RiemannSphere) := by
  let : ConnectedSpace B := hs.connectedSpace hp.continuous
  exact nonempty_diffeomorph_sphere_of_surjective_firstHomology
    (surjective_firstHomology_map_curve hp hs hconn) hx

end ComplexGeometry
