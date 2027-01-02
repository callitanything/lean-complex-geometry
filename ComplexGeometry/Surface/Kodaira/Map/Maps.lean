module

import ComplexGeometry.Surface.Kodaira.Map.Lift
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
import ComplexGeometry.Topology.Covering.Homology.LiftPowers
public import ComplexGeometry.Algebra.Affine.FiberMap
public import ComplexGeometry.Surface.Kodaira.Presentation
import ComplexGeometry.Manifold.Quotient.QuotientModels
import Mathlib.Analysis.Convex.Contractible

/-!
# Holomorphic maps between affine presentations
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry.KodairaData.IsPresentation

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {d e : KodairaData}
  {p : ℂ × ℂ → X} {q : ℂ × ℂ → Y} (hp : d.IsPresentation E p) (hq : e.IsPresentation F q)

include hp hq

theorem affine_lift (hd : d.c ≠ 0) {f : X → Y}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) {x y : ℂ × ℂ} (he : q y = f (p x)) :
    ∃ A : AffineFiberMap, A.MapsPeriods d e ∧ A.apply x = y ∧ q ∘ A.apply = f ∘ p := by
  obtain ⟨u, ⟨hu, hxy, hcomm⟩, _⟩ := existsUnique_contMDiff_lift hq.quotient.isCoveringMap
    hq.localDiffeomorph (hf.comp hp.localDiffeomorph.contMDiff) (x := x) he
  have h : d.RespectsPowers e 1 u := by
    intro g
    rw [pow_one]
    refine exists_smul_lift_period hq.quotient hu.continuous g (fun z ↦ ?_)
    change (q ∘ u) (g • z) = (q ∘ u) z
    rw [hcomm, comp_apply, comp_apply, hp.proj_smul]
  obtain ⟨A, rfl, hc⟩ := h.affine hd Nat.one_pos
    ((contMDiff_iff_contDiff.mp hu).differentiable (by simp))
  exact ⟨A, h.mapsPeriods hc, hxy, hcomm⟩

theorem holomorphic_iff (hd : d.c ≠ 0) {f : X → Y} :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f ↔
      ∃ A : AffineFiberMap, A.MapsPeriods d e ∧ q ∘ A.apply = f ∘ p := by
  constructor
  · intro hf
    obtain ⟨y, hy⟩ := hq.surjective (f (p 0))
    obtain ⟨A, ha, _, he⟩ := hp.affine_lift hq hd hf hy
    exact ⟨A, ha, he⟩
  rintro ⟨A, _, he⟩
  apply contMDiff_of_surjective_chart hp.localDiffeomorph hp.surjective
  rw [← he]
  exact hq.localDiffeomorph.contMDiff.comp A.contDiff.contMDiff

theorem descend {A : AffineFiberMap} (h : A.MapsPeriods d e) :
    ∃! f : X → Y, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f ∧ q ∘ A.apply = f ∘ p := by
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  let f := q ∘ A.apply ∘ s
  have he : q ∘ A.apply = f ∘ p := by
    funext x
    obtain ⟨g, hg⟩ := (hp.orbits x (s (p x))).mp (hs _).symm
    obtain ⟨k, hk⟩ := h.respects g
    apply (hq.orbits _ _).mpr
    exact ⟨k, (hk x).symm.trans (by rw [pow_one, hg, comp_apply])⟩
  refine ⟨f, ⟨?_, he⟩, fun l hl ↦ ?_⟩
  · apply contMDiff_of_surjective_chart hp.localDiffeomorph hp.surjective
    rw [← he]
    exact hq.localDiffeomorph.contMDiff.comp A.contDiff.contMDiff
  exact hp.surjective.injective_comp_right (hl.2.symm.trans he)

end ComplexGeometry.KodairaData.IsPresentation
