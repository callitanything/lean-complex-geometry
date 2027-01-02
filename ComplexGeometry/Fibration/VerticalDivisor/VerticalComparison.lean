module

import ComplexGeometry.Divisor.LineBundle.Pullback.DivisorPullbackFrame
public import ComplexGeometry.Fibration.VerticalDivisor.VerticalOrder
import ComplexGeometry.LineBundle.Frame.FrameComparison
public import ComplexGeometry.Curve.Divisor.Section.EffectiveDivisor
import ComplexGeometry.LineBundle.Morphism.DivisibilityOn

/-!
# Comparing a vertical section with an effective divisor downstairs

After removing the same scalar power the source is a frame and the
target is residual. The comparison preserves the two given sections.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {u v : L.sections} {T H : HolomorphicFunction E M}
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p}
  {t : HolomorphicFunction ℂ B} {b : B}
  {r : B → ℕ}
  [T1Space B] {D : Function.locallyFinsupp B ℤ} (hD : 0 ≤ D)
  (h : ∀ b, HasVerticalOrderAt hp u b (D b).toNat)

include h

theorem exists_vertical_comparison_on (ho : IsOpenMap p) {W : Opens B} (hbW : b ∈ W) :
    ∃ (U : Opens B) (hb : b ∈ U), U ≤ W ∧
      ∃ (t : HolomorphicFunction ℂ U), IsSingleParameter t ⟨b, hb⟩ ∧
        ∃ (s : ((CurveDivisor.line D).pullback hp).sectionsOn (fiberTube hp.continuous U))
          (w : L.sectionsOn (fiberTube hp.continuous U)),
          (∀ x, s.val x ≠ 0) ∧
          ((CurveDivisor.line D).pullback hp).toOpen (fiberTube hp.continuous U)
              ((CurveDivisor.line D).pullbackSections hp (CurveDivisor.canonicalSection D hD)) =
            (holomorphicPullback (contMDiff_tubeProjection hp U) t ^ (D b).toNat) • s ∧
          L.toOpen (fiberTube hp.continuous U) u =
            (holomorphicPullback (contMDiff_tubeProjection hp U) t ^ (D b).toNat) • w ∧
          IsResidual (holomorphicPullback (contMDiff_tubeProjection hp U) t) w := by
  let W' : Opens B := W ⊓ CurveDivisor.domain D b
  have hb' : b ∈ W' := ⟨hbW, CurveDivisor.mem_domain D b⟩
  obtain ⟨U, hbU, hUW, t, ht, htval, w, hw, hres⟩ := (h b).exists_on ho hb'
  obtain ⟨s, hs, hsec⟩ := CurveDivisor.exists_pullback_frame hp D hD
    (hUW.trans (inf_le_right : W' ≤ CurveDivisor.domain D b)) htval
  exact ⟨U, hbU, hUW.trans (inf_le_left : W' ≤ W), t, ht, s, w, hs, hsec, hw, hres⟩

theorem dividesSection_of_vertical_order (ho : IsOpenMap p) :
    DividesSection ((CurveDivisor.line D).pullbackSections hp (CurveDivisor.canonicalSection D hD)) u := by
  apply dividesSection_of_locally (CurveDivisor.dense_pullback_canonicalSection hp D hD ho)
  intro x
  obtain ⟨U, hb, hU, t, ht, s, w, hs, hsec, hw, hres⟩ :=
    exists_vertical_comparison_on hD h ho (W := ⊤) (b := p x) (by simp)
  refine ⟨fiberTube hp.continuous U, hb, ?_⟩
  rw [hsec, hw]
  exact dividesSection_smul_frame hs _ w

end ComplexGeometry.LineCocycle
