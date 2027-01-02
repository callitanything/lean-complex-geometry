module

public import ComplexGeometry.Fibration.DirectImage.Frame.RegularFiberDimension
import ComplexGeometry.Fibration.DirectImage.RankOne.RegularDirectFrame
import ComplexGeometry.Fibration.Canonical.Restriction.PuncturedFiber
public import ComplexGeometry.Divisor.Arc.ArcCoefficient
public import ComplexGeometry.Fibration.DirectImage.Frame.DirectFrame

/-!
# A direct frame away from the marked point

Finite arc order ensures that the section is not identically zero
on any sufficiently close regular fiber off the marked point.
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
theorem exists_punctured_frame_of_arc
    (hr : ∀ᶠ a in 𝓝[≠] b, ∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a hd = 1)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0)
    (h0 : p (c 0) = b) (hU : b ∈ U) (hm : Filter.map (p ∘ c) (𝓝[≠] 0) = 𝓝[≠] b)
    {s : L.sectionsOn (fiberTube hp.continuous U)} (hn : curveOrderAt (L.arcCoeff s c) 0 ≠ ⊤) :
    ∃ V : Opens B, ∃ i : V ≤ U, b ∈ V ∧
      ∀ W : Opens B, ∀ j : W ≤ V, b ∉ W →
        IsDirectFrame hp (L.restrictSections (fiberTube_mono hp.continuous (j.trans i)) s) := by
  classical
  have hnear : ∀ᶠ a in 𝓝 b, a ≠ b →
      (∃ hd : ∀ x, p x = a → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
        regularFiberSectionDimension hp L a hd = 1) ∧
      (∃ x : fiberTube hp.continuous U, p x.val = a ∧ s.val x ≠ 0) := by
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp (hr.and (eventually_nonzero_on_fibers_of_arc hc h0 hU hm hn)))
  obtain ⟨S, hS, hSo, hbS⟩ := mem_nhds_iff.mp hnear
  let V : Opens B := ⟨S ∩ U, hSo.inter U.isOpen⟩
  have hi : V ≤ U := fun _ hy ↦ hy.2
  refine ⟨V, hi, ⟨hbS, hU⟩, ?_⟩
  intro W j hbW
  have hreg (a : W) : ∃ hd : ∀ x, p x = a.val →
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x),
      regularFiberSectionDimension hp L a.val hd = 1 :=
    (hS (j a.property).1 (fun he ↦ hbW (he ▸ a.property))).1
  let hd : ∀ (a : W) (x : M), p x = a.val →
      Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x) := fun a ↦ (hreg a).choose
  have hdim : ∀ a : W, let A := regularFiberAtlas e hp a.val (hd a)
      letI := A.chartedSpace
      letI := A.isManifold
      Module.finrank ℂ (L.pullback A.contMDiff_val).sections = 1 := by
    intro a
    have hh := (hreg a).choose_spec
    rw [regularFiberSectionDimension_eq_finrank,
      regularFiberSections_eq hp L a.val (hd a) (regularFiberAtlas e hp a.val (hd a))] at hh
    exact hh
  apply isDirectFrame_of_ne_zero_on_fibers e hp hd hdim
  intro a
  have ha : a.val ≠ b := fun he ↦ hbW (he ▸ a.property)
  obtain ⟨x, hx, hxne⟩ := (hS (j a.property).1 ha).2
  let y : fiberTube hp.continuous W := ⟨x.val, by change p x.val ∈ W; rw [hx]; exact a.property⟩
  refine ⟨y, ?_, ?_⟩
  · apply Subtype.ext
    exact hx
  · simpa [y, restrictSections_apply] using hxne

end ComplexGeometry.LineCocycle
