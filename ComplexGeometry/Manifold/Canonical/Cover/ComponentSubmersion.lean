module

import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
import ComplexGeometry.Fibration.LocalProduct.Ehresmann
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
public import ComplexGeometry.Manifold.Canonical.Cover.RootComponent
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Families arising from one component of a canonical root cover

The map to the base is still a proper holomorphic submersion. Over
sufficiently small tubes its fibers are connected, for all choices of
degree, frame and component on that tube.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

section Component

variable {U : Opens B}
  {n : ℕ} {s : canonicalPower E (fiberTube hp.continuous U) n}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem contMDiff_componentProjection :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ (tubeProjection hp.continuous U ∘ a.componentBase) := by
  exact (contMDiff_tubeProjection hp U).comp (a.isLocalDiffeomorph_componentBase.contMDiff)

include hd in
omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem surjective_mfderiv_componentProjection (x : a.component) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) (tubeProjection hp.continuous U ∘ a.componentBase) x) := by
  rw [mfderiv_comp x ((contMDiff_tubeProjection hp U (a.componentBase x)).mdifferentiableAt (by simp))
    ((a.isLocalDiffeomorph_componentBase x).mdifferentiableAt (by simp))]
  exact (surjective_mfderiv_tubeProjection hp (a.componentBase x) (hd (a.componentBase x).val)).comp
    ((a.isLocalDiffeomorph_componentBase x).mfderivToContinuousLinearEquiv (by simp)).surjective

variable [T2Space M] [ConnectedSpace (fiberTube hp.continuous U)]

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem isProperMap_componentProjection (hpr : IsProperMap p) :
    IsProperMap (tubeProjection hp.continuous U ∘ a.componentBase) := by
  exact (isProperMap_tubeProjection hp.continuous hpr U).comp a.isProperMap_componentBase

omit [FiniteDimensional ℂ D] [IsManifold 𝓘(ℂ, D) ∞ B] in
theorem surjective_componentProjection (hsur : Surjective p) :
    Surjective (tubeProjection hp.continuous U ∘ a.componentBase) := by
  exact (surjective_tubeProjection hp.continuous hsur U).comp a.surjective_componentBase

end Component

variable [T2Space M] [SigmaCompactSpace M] [T2Space B]
  (hpr : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hpr hd hc in
theorem exists_tube_connected_componentProjection {b : B} {W : Opens B} (hb : b ∈ W) :
    ∃ U : Opens B, b ∈ U ∧ U ≤ W ∧ IsConnected (U : Set B) ∧
      ConnectedSpace (fiberTube hp.continuous U) ∧
      ∀ {n : ℕ} {s : canonicalPower E (fiberTube hp.continuous U) n}
      {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0} (a : CanonicalRoot s hn hs),
        ∀ c : U, IsConnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}) := by
  have hs : Surjective p := by
    intro y
    obtain ⟨x, hx⟩ := (hc y).nonempty
    exact ⟨x, hx⟩
  obtain ⟨U, V, hbU, hUW, hV, ⟨φ⟩, e, he⟩ := exists_convex_tubeProduct hp hpr hs hd hb
  have hVc : IsConnected (V : Set D) := hV.isConnected ⟨φ ⟨b, hbU⟩, (φ ⟨b, hbU⟩).property⟩
  let : ConnectedSpace V := isConnected_iff_connectedSpace.mp hVc
  let : ConnectedSpace U := φ.toHomeomorph.connectedSpace_iff.mpr inferInstance
  have hUc : IsConnected (U : Set B) := isConnected_iff_connectedSpace.mpr inferInstance
  let : ConnectedSpace (fiberTube hp.continuous U) := connectedSpace_fiberTube hp.continuous hpr hc hUc
  refine ⟨U, hbU, hUW, hUc, inferInstance, ?_⟩
  intro n s hn hs a c
  exact isConnected_fiber_of_tube_cover hp.continuous a.isCoveringMap_componentBase e he φ.toHomeomorph hV c

end ComplexGeometry
