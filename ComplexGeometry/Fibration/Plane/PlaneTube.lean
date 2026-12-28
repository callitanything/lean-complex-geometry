module

public import ComplexGeometry.Fibration.Plane.PlaneFibre
public import ComplexGeometry.Topology.Map.Connected.ProperTrace

/-!
# First homology of an open tube over a topological disc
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
  (a : U) (ha : ∀ x, p x = a.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))

include hpr hs e hd ha in
theorem surjective_rationalHomology_inclusionInTube
    (hc : ∀ y ∈ U, IsPreconnected (p ⁻¹' {y})) :
    Surjective (RationalHomology.map (inclusionInTube (⟨p, hp.continuous⟩ : C(M, B)) a) 1) := by
  let : ConnectedSpace U := e.connectedSpace_iff.mpr inferInstance
  have hU : IsConnected (U : Set B) := isConnected_iff_connectedSpace.mpr inferInstance
  have hf (y : B) (hy : y ∈ U) : IsConnected (p ⁻¹' {y}) :=
    ⟨hs y, hc y hy⟩
  let : ConnectedSpace (fibreTube hp.continuous U) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_preimage_of_closedMap hpr.isClosedMap hU hf)
  let q := tubeProjection hp.continuous U
  have hq := contMDiff_tubeProjection hp U
  have hqc : IsPreconnected (q ⁻¹' {a}) :=
    (isConnected_fibre_tubeProjection hp.continuous a (hf a a.property)).isPreconnected
  apply (surjective_inclusionInTube_iff (⟨p, hp.continuous⟩ : C(M, B)) a).mpr
  exact surjective_rationalHomology_fibre_plane hq b e
    (isProperMap_tubeProjection hp.continuous hpr U)
    (surjective_tubeProjection hp.continuous hs U)
    (fun x hx ↦ surjective_mfderiv_tubeProjection hp x
      (hd x.val x.property (fun h ↦ hx (Subtype.ext h)))) a
    (fun x hx ↦ surjective_mfderiv_tubeProjection hp x
      (ha x.val (congrArg Subtype.val hx))) hqc

end ComplexGeometry
