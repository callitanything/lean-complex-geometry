module

public import ComplexGeometry.Surface.Inoue.Family.InoueOverOpen
import ComplexGeometry.Fibration.Connected.FiberTrace
public import ComplexGeometry.Topology.Period.Cocycle.PeriodPotential
import ComplexGeometry.AnalyticSet.Period.AnalyticExtension
import ComplexGeometry.Topology.Betti.BettiCharacter

/-!
# Periods across the exceptional fibers of an Inoue fibration

The inverse image of the selected open set is proper over it. The
exceptional fibers are arbitrary. The height character is defined on
the entire space, with a prescribed restriction to the smooth part.
-/

@[expose] public noncomputable section

open Function Set Filter TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

variable {E F M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
theorem pathConnected [PreconnectedSpace M] : PathConnectedSpace (fiberTube hp.continuous V) := by
  obtain ⟨x,_⟩ := h.tube.surjective hn.to_subtype.some
  exact (isAnalyticComplement_fiberTube hp hd).pathConnected ⟨x.val,x.property⟩

theorem exists_positive_period [PreconnectedSpace M] :
    ∃ L : FirstHomology M →+ ℝ, HasPeriodPotential L ∧ L ≠ 0 ∧
      ∀ b ∈ V, ∃ a : FirstHomology (π ⁻¹' {b}), 0 < L (FirstHomology.map
        (⟨Subtype.val,continuous_subtypeVal⟩ : C(π ⁻¹' {b},M)) a) := by
  let := h.pathConnected hd hn
  let U := fiberTube hp.continuous V
  let : ConnectedSpace M := ⟨Nonempty.map (Subtype.val : U → M) inferInstance⟩
  obtain ⟨W,hW⟩ := h.exists_upperAtlas_positive
  obtain ⟨L,hL,he⟩ := (isAnalyticComplement_fiberTube hp hd).exists_extension_logPeriod W
  have hpos (b : B) (hb : b ∈ V) : ∃ a : FirstHomology (π ⁻¹' {b}), 0 < L (FirstHomology.map
      (⟨Subtype.val,continuous_subtypeVal⟩ : C(π ⁻¹' {b},M)) a) := by
    let c : V := ⟨b,hb⟩
    obtain ⟨a,ha⟩ := hW c
    refine ⟨a,?_⟩
    rw [← he,AddMonoidHom.comp_apply,← FirstHomology.map_comp] at ha
    exact ha
  refine ⟨L,hL,?_,hpos⟩
  obtain ⟨b,hb⟩ := hn
  obtain ⟨a,ha⟩ := hpos b hb
  intro h0
  rw [h0,AddMonoidHom.zero_apply] at ha
  exact lt_irrefl _ ha

theorem firstBettiNumber_pos [PreconnectedSpace M] : 0 < firstBettiNumber M := by
  obtain ⟨_,_,hl,_⟩ := h.exists_positive_period hd hn
  exact firstBettiNumber_pos_of_character hl

end HasInoueFibersOn

end ComplexGeometry
