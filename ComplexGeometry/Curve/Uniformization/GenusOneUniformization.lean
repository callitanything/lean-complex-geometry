module

import ComplexGeometry.Curve.Uniformization.CurveTorusOrbit
import ComplexGeometry.Curve.Canonical.DualCurveFrame
import ComplexGeometry.Curve.Canonical.CurveCanonicalDegree
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.Flow.Local.HolomorphicTrajectory
public import ComplexGeometry.Torus.TranslationProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The lattice quotient of a compact connected genus one curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

/-- A pointed presentation with time dual to the selected canonical frame. -/
theorem exists_curve_quotient_of_frame (s : (canonicalLine ℂ B).sections)
    (hs : ∀ b, s.val b ≠ 0) (b : B) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∃ e : AddAction.orbitRel.Quotient L ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B,
        e (translationProjection L 0) = b ∧
          IsHolomorphicTrajectory (fun y ↦ (s.val y)⁻¹) (e ∘ translationProjection L) :=
  exists_torus_trajectory (fun y ↦ isHolomorphicVectorFieldAt_reciprocal s (hs y))
    (fun y ↦ inv_ne_zero (hs y)) b

theorem exists_curve_quotient_of_genus_one (hg : curveGenus B = 1) (b : B) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∃ e : AddAction.orbitRel.Quotient L ℂ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ B, e (translationProjection L 0) = b := by
  obtain ⟨s,hs⟩ := (LineCocycle.isTrivial_canonicalLine_iff_genus_eq_one B).mpr hg
  obtain ⟨L,hL,hl,e,he,-⟩ := exists_curve_quotient_of_frame s hs b
  exact ⟨L,hL,hl,e,he⟩

theorem isComplexTorus_iff_curveGenus_eq_one :
    IsComplexTorus ℂ B ↔ curveGenus B = 1 := by
  constructor
  · intro h
    have ho := h.canonicalOrder_eq_one
    by_contra hg
    simp [LineCocycle.canonicalOrder_curve,hg] at ho
  intro hg
  obtain ⟨b⟩ := (inferInstance : Nonempty B)
  obtain ⟨L,hL,hl,e,-⟩ := exists_curve_quotient_of_genus_one hg b
  exact ⟨L,hL,hl,⟨e⟩⟩

end ComplexGeometry
