module

import ComplexGeometry.Curve.Branch.BranchDirections
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.Immersion.UniqueImmersion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Fibers of a normalization with equal-value extension on a surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) {x : X}
  [FiniteDimensional ℂ E] [T2Space X] {S : Set X}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (he : ∀ x, ExtendsEqualValues h.holomorphic x)

include d he

omit [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem fiber_eq_pair_of_ne {b c : B} (hc : i b = i c) (hn : b ≠ c) :
    i ⁻¹' {i b} = {b,c} := by
  have hl := (he (i b)).card_le h.holomorphic
  rw [Nat.card_coe_set_eq,d] at hl
  symm
  refine eq_of_subset_of_ncard_le ?_ ?_ (h.finite (i b))
  · rintro a (rfl | h')
    · exact rfl
    · exact (congrArg i (show a = c from h')).trans hc.symm
  · rwa [ncard_pair hn]

theorem slice_iff_unique (b : B) :
    IsHolomorphicSliceAt ℂ ℂ E S (i b) ↔ ∀ c, i c = i b → c = b := by
  refine ⟨h.unique b,fun hu ↦ ?_⟩
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [d,finrank_prod])
  rw [← h.range_eq]
  exact isHolomorphicSliceAt_of_unique_immersion h.holomorphic e h.proper.isClosedMap hu
    ((he (i b)).injective_branch h.holomorphic rfl)

theorem existsUnique_partner {b : B} (hn : ¬ IsHolomorphicSliceAt ℂ ℂ E S (i b)) :
    ∃! c, i c = i b ∧ c ≠ b := by
  rw [h.slice_iff_unique d he] at hn
  push Not at hn
  obtain ⟨c,hc,hcb⟩ := hn
  refine ⟨c,⟨hc,hcb⟩,fun a ha ↦ ?_⟩
  have hmem : a ∈ i ⁻¹' {i b} := ha.1
  rw [h.fiber_eq_pair_of_ne d he hc.symm hcb.symm] at hmem
  exact (mem_insert_iff.mp hmem).resolve_left ha.2

theorem exists_pair_of_singular (hx : x ∈ S) (hn : ¬ IsHolomorphicSliceAt ℂ ℂ E S x) :
    ∃ b c, b ≠ c ∧ i ⁻¹' {x} = {b,c} := by
  obtain ⟨b,rfl⟩ := h.exists_point hx
  obtain ⟨c,⟨hc,hcb⟩,_⟩ := h.existsUnique_partner d he hn
  exact ⟨b,c,hcb.symm,h.fiber_eq_pair_of_ne d he hc.symm hcb.symm⟩

end IsCurveNormalization

end ComplexGeometry
