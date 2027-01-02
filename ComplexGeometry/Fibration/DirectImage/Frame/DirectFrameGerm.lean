module

import ComplexGeometry.Fibration.DirectImage.RankOne.PuncturedFrame
import ComplexGeometry.Fibration.DirectImage.ExtendDirectFrame
public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrame
public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension

/-!
# A direct frame from a single nonzero germ

For an open and closed holomorphic map to a curve no condition on
the dimension of the section space is needed at the center.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {b : B} {U : Opens B} {c : ℂ → M}

include e in
theorem exists_directFrame_of_nonzero_germ (ho : IsOpenMap p) (hcl : IsClosedMap p)
    (hr : ∀ᶠ a in 𝓝[≠] b, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a hd = 1)
    (hU : b ∈ U) (s : L.sectionsOn (fiberTube hp.continuous U))
    (hs : ∀ V : Opens B, ∀ j : V ≤ U, b ∈ V →
      L.restrictSections (fiberTube_mono hp.continuous j) s ≠ 0) :
    ∃ V : Opens B, V ≤ U ∧ b ∈ V ∧
      ∃ t : L.sectionsOn (fiberTube hp.continuous V), IsDirectFrame hp t := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  obtain ⟨c, h0, hc, hm, hn⟩ := exists_finite_order_arc hp ho hcl hU s hs
  obtain ⟨V, hVU, hcV, t, ht⟩ := exists_minimal_arc_order (by simpa [h0] using hU) s hn
  obtain ⟨W, hWV, hbW, hframe⟩ :=
    exists_punctured_frame_of_arc e hp hr hc h0 (by simpa [h0] using hcV) hm ht.1
  refine ⟨W, hWV.trans hVU, hbW,
    L.restrictSections (fiberTube_mono hp.continuous hWV) t, ?_⟩
  apply isDirectFrame_of_minimal_arc_order hp ho
    (ht.restrict hWV (by simpa [h0] using hbW) hc.continuousAt) hc h0 hm
  intro Z hZW hbZ
  simpa only [restrictSections_trans] using hframe Z hZW hbZ

end ComplexGeometry.LineCocycle
