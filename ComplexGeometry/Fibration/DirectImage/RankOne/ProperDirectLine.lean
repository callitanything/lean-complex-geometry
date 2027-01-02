module

import ComplexGeometry.Fibration.DirectImage.RankOne.RankOneExtension
import ComplexGeometry.Fibration.DirectImage.RankOne.RegularDirectFrame
public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrame
public import ComplexGeometry.Fibration.Section.FiberDimension

/-!
# Rank-one direct images under proper submersions to curves

The local theorem applies over any regular open. For a submersion
over the entire base it produces a line and the actual isomorphism
of sheaves of holomorphic modules.
-/

public section

open CategoryTheory Function Set IsManifold TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry.LineCocycle

variable {M B : Type} {E F κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

include hpr hr in
theorem exists_directFrame_of_proper_regular (b : V) :
    ∃ U : Opens B, U ≤ V ∧ b.val ∈ U ∧ ∃ s : L.sectionsOn (fiberTube hp.continuous U),
      IsDirectFrame hp s ∧ ∀ c : U, ∃ x, tubeProjection hp.continuous U x = c ∧ s.val x ≠ 0 := by
  obtain ⟨U, i, hb, s, hs⟩ := exists_tube_section_of_finrank_one e hp hpr hd hr b
  exact ⟨U, i, hb, s, isDirectFrame_of_ne_zero_on_fibers e hp
    (fun c ↦ hd (Opens.inclusion i c)) (fun c ↦ hr (Opens.inclusion i c)) s hs, hs⟩

include hpr in
/-- No compactness of the base or connectedness of the fibers is required. -/
theorem exists_directImageLine_of_proper_submersion
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
    (hr : ∀ b, fiberSectionDimension e hp hd L b = 1) :
    ∃ A : LineCocycle ℂ B B,
      Nonempty (A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf) := by
  apply (exists_directImageLine_iff hp L).mpr
  intro b
  obtain ⟨U, _, hb, s, hf, _⟩ := exists_directFrame_of_proper_regular e hp hpr
    (V := ⊤) (L := L) (fun _ x _ ↦ hd x) (fun c ↦ hr c.val) ⟨b, Opens.mem_top b⟩
  exact ⟨U, hb, s, hf⟩

end ComplexGeometry.LineCocycle
