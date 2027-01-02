module

import ComplexGeometry.Surface.Inoue.Period.TubePeriod
public import ComplexGeometry.Surface.Inoue.Family.InoueOverOpen
import ComplexGeometry.Fibration.Connected.FiberTrace
import ComplexGeometry.Fibration.Tube.Disc.OpenTubeHomology
import ComplexGeometry.Manifold.Submersion.SubmersionSection
import ComplexGeometry.Topology.Betti.VerticalCharacter

/-!
# The first Betti number for Inoue fibers off a closed discrete subset
-/

public section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

universe u

variable {E F : Type*} {M B : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [TopologicalSpace B] [T2Space B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ F] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B] {π : M → B}
  {e : E ≃ₗ[ℂ] F × ℂ} {hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π}
  {V : Opens B} (h : HasInoueFibersOn e hp V)
  (hd : IsDiscrete (V : Set B)ᶜ) (hn : (V : Set B).Nonempty)

namespace HasInoueFibersOn

include h hd hn

omit [T2Space M] [T2Space B] in
theorem surjective_firstHomology_map [PreconnectedSpace B] :
    Surjective (FirstHomology.map (⟨π,hp.continuous⟩ : C(M,B))) := by
  let := ChartedSpace.locallyPathConnectedSpace E M
  have hid : IsAnalyticComplement ℂ ℂ V :=
    isAnalyticComplement_fiberTube (f := id) (E := ℂ) contMDiff_id hd
  exact surjective_firstHomology_map_of_open_tube hp.continuous hid hn
    (isOpenMap_of_surjective_mfderiv e (contMDiff_tubeProjection hp V) h.submersion)
    h.tube.surjective (fun b ↦ (h.tube.isConnected b).isPreconnected)

theorem firstBettiNumber_add_one_le [PreconnectedSpace M] [PreconnectedSpace B] :
    firstBettiNumber B + 1 ≤ firstBettiNumber M := by
  obtain ⟨L,_,_,hL⟩ := h.exists_positive_period hd hn
  have hs := h.surjective_firstHomology_map hd hn
  obtain ⟨b,hb⟩ := hn
  obtain ⟨a,ha⟩ := hL b hb
  exact firstBettiNumber_add_one_le_of_character hs
    (L := L) (FirstHomology.map_fiber (⟨π,hp.continuous⟩ : C(M,B)) (b := b) a) ha.ne'

end HasInoueFibersOn

end ComplexGeometry
