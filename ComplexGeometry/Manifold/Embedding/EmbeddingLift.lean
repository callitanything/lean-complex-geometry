module

import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
import TauCeti.Geometry.Manifold.Immersion.Differential
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Holomorphic parametrizations of embedded submanifolds

An embedding with injective derivative is initial for holomorphic maps.
For a compact source and a connected target of the same dimension this
also rules out strict containment of two images.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {F E X M : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace M] [ChartedSpace E M] {i : X → M}
  [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,F) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ M]
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hei : Topology.IsEmbedding i)
  (hdi : ∀ x, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i x))

include hi hei hdi

theorem contMDiff_of_comp_embedding {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold 𝓘(ℂ,G) ∞ Y] {p : Y → X}
    (h : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,E) ∞ (i ∘ p)) : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,F) ∞ p := by
  intro y
  have hn := (hi.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ
    (mem_univ (p y)) (by simp)).mpr (hdi (p y))
  exact (ContMDiffAt.iff_comp_isImmersionAt (f := p) hn).mpr
    ⟨(hei.continuous_iff.mpr h.continuous).continuousAt,h y⟩

theorem existsUnique_lift_of_embedding {G Y : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold 𝓘(ℂ,G) ∞ Y] {j : Y → M}
    (hj : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,E) ∞ j) (hs : range j ⊆ range i) :
    ∃! p : Y → X, ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,F) ∞ p ∧ i ∘ p = j := by
  choose p hp using fun y ↦ hs (mem_range_self y)
  have he : i ∘ p = j := funext hp
  refine ⟨p,⟨contMDiff_of_comp_embedding hi hei hdi (he.symm ▸ hj),he⟩,?_⟩
  exact fun q hq ↦ funext fun y ↦ hei.injective (congrFun (hq.2.trans he.symm) y)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {j : Y → M} (hj : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ j)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) j y))

include hj hdj

theorem range_eq_of_subset_immersion [FiniteDimensional ℂ F] [T2Space X] [PreconnectedSpace X]
    [Nonempty Y] [CompactSpace Y] (hs : range j ⊆ range i) : range j = range i := by
  obtain ⟨p,⟨hp,he⟩,_⟩ := existsUnique_lift_of_embedding hi hei hdi hj hs
  have hd : IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ p := by
    apply isLocalDiffeomorph_of_injective_mfderiv hp
    intro y
    have h := hdj y
    rw [← he,mfderiv_comp y ((hi _).mdifferentiableAt (by simp))
      ((hp _).mdifferentiableAt (by simp))] at h
    exact fun u v huv ↦ h (by simp only [ContinuousLinearMap.comp_apply,huv])
  have hc : IsClopen (range p) :=
    ⟨isCompact_range hp.continuous |>.isClosed,hd.isOpen_range⟩
  rw [← he,range_comp,hc.eq_univ (range_nonempty _),image_univ]

theorem exists_equiv_of_range_eq_embedding (hej : Topology.IsEmbedding j)
    (he : range j = range i) :
    ∃ p : Y ≃ₘ^∞⟮𝓘(ℂ,F),𝓘(ℂ,F)⟯ X, i ∘ p = j := by
  obtain ⟨p,⟨hp,ep⟩,_⟩ := existsUnique_lift_of_embedding hi hei hdi hj he.le
  obtain ⟨q,⟨hq,eq⟩,_⟩ := existsUnique_lift_of_embedding hj hej hdj hi he.ge
  have h₁ : LeftInverse q p := fun y ↦ hej.injective ((congrFun eq (p y)).trans (congrFun ep y))
  have h₂ : RightInverse q p := fun x ↦ hei.injective ((congrFun ep (q x)).trans (congrFun eq x))
  exact ⟨⟨⟨p,q,h₁,h₂⟩,hp,hq⟩,ep⟩

end ComplexGeometry
