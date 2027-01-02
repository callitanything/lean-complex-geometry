module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Restricting a germ to an open target

An arc need only land in the open near its marked point. Away from that
neighborhood one may use any value in the open.
-/

public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

theorem exists_contMDiffAt_to_open {φ : N → M} {y : N} {U : Opens M}
    (hφ : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ φ y) (hy : φ y ∈ U) :
    ∃ ψ : N → U, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ ψ y ∧
      (Subtype.val ∘ ψ) =ᶠ[𝓝 y] φ := by
  classical
  let ψ : N → U := fun z ↦ if hz : φ z ∈ U then ⟨φ z, hz⟩ else ⟨φ y, hy⟩
  have he : (Subtype.val ∘ ψ) =ᶠ[𝓝 y] φ := by
    filter_upwards [hφ.continuousAt.eventually (U.isOpen.mem_nhds hy)] with z hz
    change φ z ∈ U at hz
    simp only [Function.comp_apply, ψ, dite_eq_left hz]
  refine ⟨ψ, ?_, he⟩
  apply (ContMDiffAt.subtypeVal_comp_iff U ψ y).mp
  exact hφ.congr_of_eventuallyEq he

omit [ChartedSpace E M] in
theorem frequently_open_iff {U : Opens M} {x : U} {P : M → Prop} :
    (∃ᶠ y in 𝓝 x, P y.val) ↔ (∃ᶠ y in 𝓝 x.val, P y) := by
  have hm : Filter.map (Subtype.val : U → M) (𝓝 x) = 𝓝 x.val :=
    U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
  have hf := (frequently_map (m := (Subtype.val : U → M)) (f := 𝓝 x) (P := P))
  rw [hm] at hf
  exact hf.symm

end ComplexGeometry
