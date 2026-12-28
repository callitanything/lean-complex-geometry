module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrameGerm
public import ComplexGeometry.Fibration.DirectImage.RankOne.ProperDirectGerm
public import ComplexGeometry.Fibration.Curve.CurveSurjection

/-!
# A local basis at an isolated exceptional value

The central fibre is unrestricted. In the global statement even
surjectivity follows from the generic dimension hypothesis.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory

variable {E F ι : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {b : B} {U : Opens B} {c : ℂ → M}

variable [T2Space M] [T2Space B]

theorem exists_directFrame_of_proper_punctured (ho : IsOpenMap p) (hpr : IsProperMap p)
    (hr : ∀ᶠ a in 𝓝[≠] b, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFibreSectionDimension e hp L a hd = 1) :
    ∃ U : Opens B, b ∈ U ∧ ∃ s : L.sectionsOn (fibreTube hp.continuous U),
      IsDirectFrame hp s := by
  obtain ⟨U, hbU, s, hs⟩ := exists_nonzero_tube_germ_of_proper e hp hpr hr
  obtain ⟨V, hVU, hbV, t, ht⟩ := exists_directFrame_of_nonzero_germ e hp ho hpr.isClosedMap hr hbU s hs
  exact ⟨V, hbV, t, ht⟩

variable [PreconnectedSpace M] [Nontrivial B]

theorem exists_directImageLine_of_generic_rank_one (hpr : IsProperMap p)
    (hr : ∀ᶠ a in Filter.codiscrete B, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFibreSectionDimension e hp L a hd = 1) :
    ∃ A : LineCocycle ℂ B B, Nonempty
      (A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf) := by
  have hsur : Surjective p := surjective_of_generic_rank_one e hp hpr hr
  have ho : IsOpenMap p := isOpenMap_of_surjective_to_curve hp hsur
  apply (exists_directImageLine_iff hp L).mpr
  intro b
  exact exists_directFrame_of_proper_punctured e hp ho hpr
    (hr.filter_mono (nhdsNE_le_codiscrete b))

end ComplexGeometry.LineCocycle
