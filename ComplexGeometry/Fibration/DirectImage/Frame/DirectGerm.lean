module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import ComplexGeometry.Sheaf.Support.SupportGerm
public import ComplexGeometry.Fibration.Tube.Filling.TubeFrame
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Nonzero germs of a direct image

On nearby fibers the witnessing sections may be chosen independently.
Finite generation gives a single tube section at the limiting point
that stays nonzero under restriction to every smaller tube.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B] {L : LineCocycle E M ι}
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p) {b : B}

theorem exists_nonzero_tube_germ_of_finiteType
    (hN : ((holomorphicPushforward hp).obj L.moduleSheaf).IsFiniteType)
    (hne : ∃ᶠ a in 𝓝 b, ∃ W : Opens B, a ∈ W ∧
      ∃ (s : L.sectionsOn (fiberTube hp.continuous W)) (x : fiberTube hp.continuous W),
        p x.val = a ∧ s.val x ≠ 0) :
    ∃ U : Opens B, b ∈ U ∧ ∃ s : L.sectionsOn (fiberTube hp.continuous U),
      ∀ V : Opens B, ∀ j : V ≤ U, b ∈ V →
        L.restrictSections (fiberTube_mono hp.continuous j) s ≠ 0 := by
  let N := (holomorphicPushforward hp).obj L.moduleSheaf
  have hsupport : b ∈ Oka.Grauert.moduleSupport N := by
    apply (Oka.Grauert.support_closed N).closure_subset
    apply mem_closure_iff_frequently.mpr
    apply hne.mono
    intro a ha
    obtain ⟨W, haW, t, x, hxa, htx⟩ := ha
    intro hzero
    obtain ⟨V, haV, hV⟩ := hzero
    let Q : Opens B := W ⊓ V
    have hxQ : p x.val ∈ Q := ⟨hxa.symm ▸ haW, hxa.symm ▸ haV⟩
    let y : fiberTube hp.continuous Q := ⟨x.val, hxQ⟩
    let r := L.restrictSections (fiberTube_mono hp.continuous (inf_le_left : Q ≤ W)) t
    have hr : r = 0 := by
      have hr' := hV (inf_le_right : Q ≤ V) r
      exact hr'
    have heval := congrArg (fun z : L.sectionsOn (fiberTube hp.continuous Q) ↦ z.val y) hr
    apply htx
    simpa [r, y, restrictSections_apply] using heval
  obtain ⟨U, hbU, t, ht⟩ := (HolomorphicModule.mem_moduleSupport_iff N hN b).mp hsupport
  refine ⟨U, hbU, t, ?_⟩
  intro V j hbV
  exact ht V j hbV

end ComplexGeometry.LineCocycle
