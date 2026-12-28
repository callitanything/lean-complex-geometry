module

public import ComplexGeometry.Surface.Fibration.Divisor.ProperFibreGenus
public import ComplexGeometry.Fibration.RegularFibre.RegularFibreOpen
public import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues
public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeProper

/-!
# The first image of the structure sheaf on a connected base open
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))
  (hg : (regularFibreAtlas e hp c hd).genus = 1)

open LineCocycle HolomorphicModule

include hpr hc hg

theorem nonempty_firstImage_frameCover_tube (U : Opens B) (hU : IsConnected (U : Set B)) :
    Nonempty (FrameCover (holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)) U) := by
  have ha (y : B) := (isPathConnected_fibre_of_one_regularFibre hp hpr hd hc y).isConnected
  let := isConnected_iff_connectedSpace.mp hU
  let := connectedSpace_fibreTube hp.continuous hpr ha hU
  let f := contMDiff_tubeProjection hp U
  let hf := isProperMap_tubeProjection hp.continuous hpr U
  obtain ⟨z,hz,hreg⟩ := (dense_regularValues_curve_of_isClosedMap hp hpr.isClosedMap).inter_open_nonempty
    U U.isOpen hU.nonempty
  let b : U := ⟨z,hz⟩
  have hb := isConnected_fibre_tubeProjection hp.continuous b (ha z)
  have hr : ∀ x, p x = b.val → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := hreg
  apply nonempty_firstImage_frameCover f hf e b
    (fun y h ↦ surjective_mfderiv_tubeProjection hp y (hr y.val (congrArg Subtype.val h))) hb
  change (tubeFibreAtlas e hp b hr).genus = 1
  rw [← (tubeFibreAtlas e hp b hr).order_eq_one_iff (hf.isCompact_preimage isCompact_singleton) hb,
    regularFibreOpen_order, (regularFibreAtlas e hp b.val hr).order_eq_one_iff
      (hpr.isCompact_preimage isCompact_singleton) (ha _)]
  exact (genus_regularFibre_eq_of_proper hp b.val hpr e c hd hc hr).trans hg

end ComplexGeometry
