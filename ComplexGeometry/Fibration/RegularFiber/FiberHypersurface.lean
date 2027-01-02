module

public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.Fibration.Connected.FiberTrace
import ComplexGeometry.LineBundle.Section.Trace
public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Manifold.Chart.ChartFunctions

/-!
# Reduced supports of fibers and zero sets of sections
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [PreconnectedSpace M]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} {U : Opens B} {V : Opens M}

theorem IsAnalyticComplement.isAnalyticHypersurface (h : IsAnalyticComplement E ℂ V)
    (hn : (V : Set M).Nonempty) :
    IsAnalyticHypersurface E (V : Set M)ᶜ := by
  intro x
  by_cases hx : x ∈ V
  · refine ⟨fun _ ↦ 1, contMDiffAt_const, ?_, ?_⟩
    · exact (Eventually.of_forall (fun _ : M ↦ (one_ne_zero : (1 : ℂ) ≠ 0))).frequently
    ·
      filter_upwards [V.isOpen.mem_nhds hx] with y hy
      simp [hy]
  · obtain ⟨g, hg, he⟩ := h x hx
    let e := chartAt E x
    have hxs : x ∈ e.source := mem_chart_source E x
    have ht : e x ∈ e.target := e.map_source hxs
    have ha : AnalyticAt ℂ ((g ∘ e) ∘ e.symm) (e x) := by
      apply hg.congr
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      simp only [Function.comp_apply, e.right_inv hz]
    have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ e) x :=
      (analyticAt_symm_chart_iff x hxs).mp ha
    refine ⟨g ∘ e, hf, ?_, ?_⟩
    · have hdense := mem_closure_iff_frequently.mp (h.dense hn x)
      exact (hdense.and_eventually he).mono (fun y hy ↦ (hy.2.mp hy.1))
    · filter_upwards [he] with y hy
      simpa [e] using (not_congr hy)

theorem isAnalyticHypersurface_fiberTube (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    (hd : IsDiscrete (U : Set B)ᶜ) (hn : (fiberTube hp.continuous U : Set M).Nonempty) :
    IsAnalyticHypersurface E (p ⁻¹' (U : Set B)ᶜ) := by
  simpa [fiberTube] using (isAnalyticComplement_fiberTube hp hd).isAnalyticHypersurface hn

theorem isAnalyticHypersurface_fiber [T1Space B] (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
    {b : B} (hn : ∃ x, p x ≠ b) :
    IsAnalyticHypersurface E (p ⁻¹' {b}) := by
  let U : Opens B := ⟨{b}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hd : IsDiscrete (U : Set B)ᶜ := by
    change IsDiscrete ({b}ᶜᶜ : Set B)
    rw [compl_compl]
    exact subsingleton_singleton.isDiscrete
  have hne : (fiberTube hp.continuous U : Set M).Nonempty := hn
  simpa [U] using isAnalyticHypersurface_fiberTube hp hd hne

theorem LineCocycle.isAnalyticHypersurface_zero {ι : Type*} {L : LineCocycle E M ι}
    {s : L.sections} (hs : s ≠ 0) : IsAnalyticHypersurface E {x | s.val x = 0} := by
  have hn : ({x | s.val x ≠ 0} : Set M).Nonempty := by
    by_contra h
    apply hs
    apply Subtype.ext
    funext x
    apply of_not_not
    intro hx
    exact h ⟨x, hx⟩
  let V : Opens M := ⟨{x | s.val x ≠ 0}, L.isOpen_nonzero s⟩
  have hh := (L.isAnalyticComplement_nonzero s).isAnalyticHypersurface hn
  change IsAnalyticHypersurface E ({x | s.val x ≠ 0}ᶜ : Set M) at hh
  simpa only [Set.compl_ofPred, not_not] using hh

end ComplexGeometry
