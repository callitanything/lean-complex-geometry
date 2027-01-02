module

public import ComplexGeometryHRR.CanonicalIntersectionScaled
public import ComplexGeometry.Surface.ProjectivePlane.Surface
public import ComplexGeometry.Surface.Blowup.DirectImage.Cohomology
public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdownBetti
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
public import ComplexGeometry.Surface.Blowup.Basic
public import ComplexGeometry.Surface.Blowup.PointBlowupManifold
public import ComplexGeometry.Surface.ProjectivePlane.Atlas
public import ComplexGeometry.Surface.ProjectivePlane.Compact
public import ComplexGeometry.Surface.ProjectivePlane.Separation
public import ComplexGeometry.Topology.Betti.BettiDuality
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel

@[expose] public section

/-! Normalize the common local integer by comparing a surface and its point blowup. -/

noncomputable section

open ComplexGeometry IsManifold TauCeti Module
open scoped ContDiff Manifold TauCeti.ComplexManifold ComplexGeometry.ProjectivePlane

namespace IndexInterop

/-- A point blowup preserves the holomorphic Euler characteristic, increases the
Euler characteristic by one, and decreases the canonical square by one. -/
theorem surfaceMultiplier_eq_one : surfaceMultiplier = 1 := by
  let e := ContinuousLinearEquiv.refl ℂ (ℂ × ℂ)
  let a : ProjectivePlane := (ProjectivePlane.affine 0).symm (0,0)
  let Y := PointBlowup e a
  let d : finrank ℂ (ℂ × ℂ) = 2 := ProjectivePlane.surface.dimension
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ × ℂ)) ProjectivePlane
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, ℂ × ℂ)) Y
  have h0 := canonical_intersection_scaled ProjectivePlane d
  have h1 := canonical_intersection_scaled Y d
  change 12 * structureEulerChar (ℂ × ℂ) ProjectivePlane - eulerChar ProjectivePlane =
    surfaceMultiplier * canonicalSquare ProjectivePlane d at h0
  change 12 * structureEulerChar (ℂ × ℂ) Y - eulerChar Y =
    surfaceMultiplier * canonicalSquare Y d at h1
  have hχ : structureEulerChar (ℂ × ℂ) Y = structureEulerChar (ℂ × ℂ) ProjectivePlane :=
    PointBlowup.structureEulerChar_eq e a
  have hK : canonicalSquare Y d = canonicalSquare ProjectivePlane d - 1 :=
    (PointBlowup.isPointBlowdown e a).canonicalSquare_eq d
  obtain ⟨hb1,hb2⟩ := PointBlowup.bettiNumbers e a
  have htop : bettiNumber ProjectivePlane 2 ≠ ⊤ := bettiNumber_ne_top_of_finiteCW _ _
  have he : eulerChar Y = eulerChar ProjectivePlane + 1 := by
    rw [← topologicalEulerChar_eq_eulerChar Y, ← topologicalEulerChar_eq_eulerChar ProjectivePlane,
      surface_eulerChar (M := Y) d, surface_eulerChar (M := ProjectivePlane) d, hb1, hb2,
      ENat.toNat_add htop (by simp : (1 : ℕ∞) ≠ ⊤), ENat.toNat_one]
    push_cast
    omega
  rw [hχ, he, hK, mul_sub, mul_one, ← h0] at h1
  omega

end IndexInterop
