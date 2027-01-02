module

import ComplexGeometry.AnalyticSet.Remmert
import ComplexGeometry.AnalyticSet.AnalyticSubsetTrace
import ComplexGeometry.Manifold.Submersion.SubmersionSection
import Mathlib.LinearAlgebra.Dimension.Constructions
public import ComplexGeometry.AnalyticSet.Basic
import ComplexGeometry.Manifold.Chart.ChartDifferential
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# A proper holomorphic map of full rank somewhere

Produce a local section by splitting the model at the given point.
The image is analytic, hence is the entire connected target.
-/

public section

open Function Set TopologicalSpace Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F X B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ,F) ∞ B] {f : X → B}

theorem IsAnalyticSubset.dense_compl [PreconnectedSpace X] {S : Set X}
    (h : IsAnalyticSubset E S) (hne : S ≠ univ) : Dense Sᶜ := by
  let U : Opens X := ⟨_,h.isClosed.isOpen_compl⟩
  have hU : IsAnalyticSubset E ((U : Set X)ᶜ : Set X) := by
    change IsAnalyticSubset E Sᶜᶜ
    rwa [compl_compl]
  exact hU.isAnalyticComplement.dense (Set.nonempty_compl.mpr hne)

theorem IsAnalyticSubset.eq_univ_of_nonempty_interior [PreconnectedSpace X] {S : Set X}
    (h : IsAnalyticSubset E S) (hi : (interior S).Nonempty) : S = univ := by
  by_contra hn
  exact hi.ne_empty (interior_eq_empty_iff_dense_compl.mpr (h.dense_compl hn))

theorem exists_local_section_at_regularPoint (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) {x : X}
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    ∃ (V : Opens B) (σ : B → X), f x ∈ V ∧ σ (f x) = x ∧
      ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ σ V ∧ ∀ y ∈ V, f (σ y) = y := by
  let L := modelDifferential E F f x
  have hr := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Surjective L from hd), finrank_top] at hr
  let e : E ≃ₗ[ℂ] L.ker × F := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_prod,add_comm,hr])
  exact exists_local_section_of_surjective_mfderiv e hf hd

theorem surjective_of_proper_regularPoint {M N : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N] [T2Space N] [PreconnectedSpace N]
    {g : M → N} (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (hp : IsProperMap g) {x : M}
    (hx : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) g x)) : Surjective g := by
  obtain ⟨V,σ,hV,_,_,he⟩ := exists_local_section_at_regularPoint hg hx
  apply range_eq_univ.mp
  apply (isAnalyticSubset_range hg hp).eq_univ_of_nonempty_interior
  have hs : (V : Set N) ⊆ range g := fun y hy ↦ ⟨σ y,he y hy⟩
  exact ⟨g x,interior_maximal hs V.isOpen hV⟩

end ComplexGeometry
