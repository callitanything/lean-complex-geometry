module

import ComplexGeometry.AnalyticSet.Component.IrreducibleImage
import ComplexGeometry.Curve.Normalization.Uniqueness
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.Basic
import ComplexGeometry.AnalyticSet.Remmert
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Surface.Normalization.Local.PuncturedSupport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Irreducibility of the image and connectedness of its normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)
variable [T2Space B] (ha : IsAnalyticHypersurface E S)

omit [IsManifold 𝓘(ℂ) ∞ B] in
include h d ha in
theorem eq_univ_of_image_covers {T : Set B} (hc : IsClosed T) (hf : S ⊆ i '' T) :
    T = univ := by
  apply eq_univ_of_forall
  intro z
  by_contra hz
  have : (𝓝[≠] z).NeBot := nhdsNE_neBot_curve z
  have hs := h.eventually_smooth (fun x _ ↦ ha.eventually_slice_surface d x) z
  obtain ⟨a,hs',ha'⟩ := (hs.and (mem_nhdsWithin_of_mem_nhds (hc.isOpen_compl.mem_nhds hz))).exists
  obtain ⟨b,hb,he⟩ := hf (h.mem a)
  exact ha' ((h.unique a hs' b he) ▸ hb)

include h d ha in
theorem connectedSpace_iff_irreducible : ConnectedSpace B ↔ IsIrreducibleAnalyticSubset E S := by
  constructor
  · intro hc
    rw [← h.range_eq]
    exact isIrreducibleAnalyticSubset_range h.holomorphic h.proper
  intro hr
  obtain ⟨x,hx⟩ := hr.nonempty
  obtain ⟨b,_⟩ := h.exists_point hx
  suffices PreconnectedSpace B from ⟨⟨b⟩⟩
  apply preconnectedSpace_iff_clopen.mpr
  intro T ht
  have ha' := (isAnalyticSubset_of_isClopen ℂ ht).image h.holomorphic h.proper
  have hb' := (isAnalyticSubset_of_isClopen ℂ ht.compl).image h.holomorphic h.proper
  have hu : S ⊆ i '' T ∪ i '' Tᶜ := by
    rw [← image_union,union_compl_self,image_univ,h.range_eq]
  rcases hr.subset_or_subset ha' hb' hu with h₁|h₂
  · exact Or.inr (h.eq_univ_of_image_covers d ha ht.isClosed h₁)
  · left
    simpa using congrArg compl (h.eq_univ_of_image_covers d ha ht.compl.isClosed h₂)

end IsCurveNormalization

end ComplexGeometry
