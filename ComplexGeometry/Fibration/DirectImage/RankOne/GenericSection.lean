module

public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
import ComplexGeometry.Fibration.DirectImage.RankOne.RankOneExtension
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Local sections near an exceptional value

Regular fibers of section dimension one occur on a punctured
neighborhood. Their extensions have nonzero restrictions over
points arbitrarily close to the missing value.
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
theorem frequently_tube_section_of_punctured_rank_one [T1Space B] (hpr : IsProperMap p)
    (hr : ∀ᶠ a in 𝓝[≠] b, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a hd = 1) :
    ∃ᶠ a in 𝓝 b, ∃ W : Opens B, a ∈ W ∧
      ∃ (s : L.sectionsOn (fiberTube hp.continuous W)) (x : fiberTube hp.continuous W),
        p x.val = a ∧ s.val x ≠ 0 := by
  classical
  have hfreq : ∃ᶠ a in 𝓝 b, a ≠ b :=
    Filter.frequently_iff_neBot.mpr (nhdsNE_neBot_curve b)
  have hnear : ∀ᶠ a in 𝓝 b, a ≠ b →
      ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
        regularFiberSectionDimension hp L a hd = 1 := by
    simpa only [mem_compl_iff, mem_singleton_iff] using (eventually_nhdsWithin_iff.mp hr)
  obtain ⟨S, hS, hSo, hbS⟩ := mem_nhds_iff.mp hnear
  let V : Opens B := ⟨S \ {b}, hSo.sdiff isClosed_singleton⟩
  have hreg (a : V) : ∃ hd : ∀ x, p x = a.val →
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a.val hd = 1 := by
    apply hS a.property.1
    simpa using a.property.2
  let hd : ∀ (a : V) (x : M), p x = a.val →
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := fun a ↦ (hreg a).choose
  have hdim : ∀ a : V, let A := regularFiberAtlas e hp a.val (hd a)
      letI := A.chartedSpace
      letI := A.isManifold
      Module.finrank ℂ (L.pullback A.contMDiff_val).sections = 1 := by
    intro a
    have hh := (hreg a).choose_spec
    rw [regularFiberSectionDimension_eq_finrank,
      regularFiberSections_eq hp L a.val (hd a) (regularFiberAtlas e hp a.val (hd a))] at hh
    exact hh
  apply (hfreq.and_eventually (hSo.mem_nhds hbS)).mono
  intro a ha
  have haV : a ∈ V := ⟨ha.2, by simpa using ha.1⟩
  obtain ⟨W, hWV, haW, s, hs⟩ :=
    exists_tube_section_of_finrank_one e hp hpr hd hdim ⟨a, haV⟩
  obtain ⟨x, hx, hxs⟩ := hs ⟨a, haW⟩
  exact ⟨W, haW, s, x, congrArg Subtype.val hx, hxs⟩

end ComplexGeometry.LineCocycle
