module

import ComplexGeometry.Fibration.Tube.Section.Construction
public import ComplexGeometry.Fibration.Canonical.Restriction.RegularLineRestriction
import ComplexGeometry.Fibration.Tube.Filling.TubeFrame
import ComplexGeometry.Fibration.Section.Chart.FiberFamily

/-!
# Extension of fiber sections in rank one

On a regular open of a proper holomorphic map to a curve, suppose the
space of sections of the restricted line is one-dimensional on each
fiber. Every point of this open has a smaller neighborhood over which
one section generates on every fiber. Neither connectedness nor any
direct image theorem is needed.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E F M B κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : M → B} {b c : B} {L : LineCocycle E M κ}
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  {V : Opens B}
  (hd : ∀ (c : V) (x : M), p x = c.val → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hr : ∀ c : V, let A := regularFiberAtlas e hp c.val (hd c)
                 letI := A.chartedSpace
                 letI := A.isManifold
                 Module.finrank ℂ (L.pullback A.contMDiff_val).sections = 1)

include hpr hr

theorem exists_tube_section_of_finrank_one (b : V) :
    ∃ U : Opens B, U ≤ V ∧ b.val ∈ U ∧ ∃ s : L.sectionsOn (fiberTube hp.continuous U),
      ∀ c : U, ∃ x, tubeProjection hp.continuous U x = c ∧ s.val x ≠ 0 := by
  obtain ⟨I, Q, hQ⟩ := FiberPatch.exists_finite_cover b.val L e hp hpr (hd b)
  let ψ := chartAt ℂ b.val
  have hb := mem_chart_source ℂ b.val
  have hmem : ∀ᶠ t in 𝓝 (ψ b.val), ψ.symm t ∈ V := by
    apply (ψ.continuousAt_symm (ψ.map_source hb)).preimage_mem_nhds
    rw [ψ.left_inv hb]
    exact V.isOpen.mem_nhds b.property
  have hdim : ∀ᶠ t in 𝓝 (ψ b.val), ∃ A : EmbeddedAtlas F E (p ⁻¹' {ψ.symm t}),
      letI := A.chartedSpace
      Module.finrank ℂ (L.pullback A.contMDiff_val).sections = 1 := by
    filter_upwards [hmem] with t ht
    exact ⟨regularFiberAtlas e hp _ (hd ⟨_, ht⟩), hr ⟨_, ht⟩⟩
  obtain ⟨i, w, hw, u, hu⟩ := hQ.exists_analytic_family hpr.isClosedMap hdim
  obtain ⟨W, hbW, s, hs⟩ := FiberPatch.exists_tube_section_of_family hp.continuous hw u hu
  let U := W ⊓ V
  let j : U ≤ W := inf_le_left
  refine ⟨U, inf_le_right, ⟨hbW, b.property⟩,
    L.restrictSections (fiberTube_mono hp.continuous j) s, ?_⟩
  intro c
  obtain ⟨x, hx, hn⟩ := hs (Opens.inclusion j c)
  let y : ↥(p ⁻¹' {c.val}) := ⟨x.val, congrArg Subtype.val hx⟩
  exact ⟨fiberToTube hp c y, tubeProjection_fiberToTube hp c y, hn⟩

theorem exists_surjective_restrictToRegularFiber (b : V) :
    ∃ (U : Opens B) (i : U ≤ V), b.val ∈ U ∧
      ∀ c : U, Surjective (L.restrictToRegularFiber e hp c (hd (Opens.inclusion i c))) := by
  obtain ⟨U, i, hb, s, hs⟩ := exists_tube_section_of_finrank_one e hp hpr hd hr b
  refine ⟨U, i, hb, fun c ↦ ?_⟩
  let c' := Opens.inclusion i c
  exact L.surjective_restrictToRegularFiber_of_finrank_one e hp c (hd c') (hr c')
    ((L.restrictToRegularFiber_ne_zero_iff e hp c (hd c') s).mpr (hs c))

end ComplexGeometry.LineCocycle
