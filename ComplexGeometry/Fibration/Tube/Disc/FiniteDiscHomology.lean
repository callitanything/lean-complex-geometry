module

public import ComplexGeometry.Fibration.Tube.Disc.FinitePlaneHomology
public import ComplexGeometry.Fibration.Plane.PlaneTube

/-!
# Finite generation of integral first homology on a disc tube

The marked fibre need not have irreducible support.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] {p : M → B}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hs : Surjective p)
  {U : Opens B} (e : ↥U ≃ₜ ℂ) (b : U)
  (hd : ∀ x, p x ∈ U → p x ≠ b.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y}))

include hpr hs e hd hc in
theorem moduleFinite_firstHomology_disc :
    Module.Finite ℤ (FirstHomology (fibreTube hp.continuous U)) := by
  let : ConnectedSpace U := e.connectedSpace_iff.mpr inferInstance
  have hU : IsConnected (U : Set B) := isConnected_iff_connectedSpace.mpr inferInstance
  have hf (y : B) (hy : y ∈ U) : IsConnected (p ⁻¹' {y}) := ⟨hs y, hc y hy⟩
  let : ConnectedSpace (fibreTube hp.continuous U) :=
    isConnected_iff_connectedSpace.mp (isConnected_preimage_of_closedMap hpr.isClosedMap hU hf)
  let q := tubeProjection hp.continuous U
  have hq := contMDiff_tubeProjection hp U
  apply moduleFinite_firstHomology_of_plane hq
    (isProperMap_tubeProjection hp.continuous hpr U)
    (surjective_tubeProjection hp.continuous hs U) e b
  · intro x hx
    exact surjective_mfderiv_tubeProjection hp x
      (hd x.val x.property (fun he ↦ hx (Subtype.ext he)))
  · intro y hy
    exact (isConnected_fibre_tubeProjection hp.continuous y (hf y.val y.property)).isPreconnected

end ComplexGeometry
