module

import ComplexGeometry.Manifold.Chart.CoordinateBall
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ANNS.ChapterI.EhresmannFibration
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Tubes of a proper holomorphic submersion

The Ehresmann trivialization is a real smooth product. Only the
underlying homeomorphism is used here. Its base can be taken to be
a coordinate ball, arbitrarily small within a prescribed neighborhood.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E D M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, D) ∞ B]
  [T2Space M] [SigmaCompactSpace M] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hpr : IsProperMap p) (hs : Surjective p)
  (hd : ∀ y, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p y))

include hpr hs hd

theorem exists_tubeProduct (b : B) :
    ∃ U : Opens B, b ∈ U ∧
      ∃ e : fiberTube hp.continuous U ≃ₜ U × ↥(p ⁻¹' {b}),
        ∀ x, (e x).1 = tubeProjection hp.continuous U x := by
  let : IsManifold 𝓘(ℝ, E) ∞ M := isManifold_real E M
  let : IsManifold 𝓘(ℝ, D) ∞ B := isManifold_real D B
  obtain ⟨_, _, _, U, hb, φ, hφ⟩ := ANNS.Ehresmann.trivialization hpr hs
    (contMDiff_real hp) (fun y ↦ surjective_mfderiv_real (hp y) (hd y)) b
  refine ⟨U, hb, φ.toHomeomorph, ?_⟩
  intro x
  exact Subtype.ext (hφ x)

theorem exists_convex_tubeProduct {b : B} {W : Opens B} (hb : b ∈ W) :
    ∃ (U : Opens B) (V : Opens D), b ∈ U ∧ U ≤ W ∧ Convex ℝ (V : Set D) ∧
      Nonempty (U ≃ₘ⟮𝓘(ℂ, D), 𝓘(ℂ, D)⟯ V) ∧
      ∃ e : fiberTube hp.continuous U ≃ₜ U × ↥(p ⁻¹' {b}),
        ∀ x, (e x).1 = tubeProjection hp.continuous U x := by
  obtain ⟨V₀, hb₀, e, he⟩ := exists_tubeProduct hp hpr hs hd b
  obtain ⟨U, V, hbU, hUV, hV, hφ⟩ := exists_convex_coordinates D (show b ∈ W ⊓ V₀ from ⟨hb, hb₀⟩)
  obtain ⟨g, hg⟩ := exists_tubeProduct_of_le hp.continuous (le_trans hUV inf_le_right) e he
  exact ⟨U, V, hbU, le_trans hUV inf_le_left, hV, hφ, g, hg⟩

theorem exists_tube_connected_fibers_of_cover {b : B} {W : Opens B} (hb : b ∈ W) :
    ∃ U : Opens B, b ∈ U ∧ U ≤ W ∧
      ∀ (Y : Type*) [TopologicalSpace Y] [ConnectedSpace Y] (q : Y → fiberTube hp.continuous U),
        IsCoveringMap q → ∀ c : U, IsConnected ((tubeProjection hp.continuous U ∘ q) ⁻¹' {c}) := by
  obtain ⟨U, V, hbU, hUW, hV, ⟨φ⟩, e, he⟩ := exists_convex_tubeProduct hp hpr hs hd hb
  refine ⟨U, hbU, hUW, ?_⟩
  intro Y _ _ q hq c
  exact isConnected_fiber_of_tube_cover hp.continuous hq e he φ.toHomeomorph hV c

end ComplexGeometry
