module

import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
import ComplexGeometry.LineBundle.Section.Identity
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.LineBundle.Basic

/-!
# Line systems in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  {ι : Type*} {L : LineCocycle E X ι} {s t : L.sections}

namespace LineCocycle

theorem exists_smul_of_algebraicDimension_zero (ha : algebraicDimension E X = 0)
    (ht : t ≠ 0) (s : L.sections) : ∃ c : ℂ, c • t = s := by
  have hd := dense_nonzero ht
  obtain ⟨c,hc⟩ := (algebraicDimension_eq_zero_iff E X).mp ha (meromorphicQuotient s t hd)
  exact ⟨c,((meromorphicQuotient_eq_constant_iff hd c).mp hc.symm).symm⟩

/-- BHPV IV.8.1(i) in terms of the cardinal rank. The argument works
without compactness or a prior finiteness result. -/
theorem rank_sections_le_one_of_algebraicDimension_zero (L : LineCocycle E X ι)
    (ha : algebraicDimension E X = 0) : Module.rank ℂ L.sections ≤ 1 := by
  apply rank_le_one_iff.mpr
  by_cases h : ∃ t : L.sections, t ≠ 0
  · obtain ⟨t,ht⟩ := h
    exact ⟨t,exists_smul_of_algebraicDimension_zero ha ht⟩
  · exact ⟨0,fun s ↦ ⟨0, (zero_smul _ _).trans (not_exists_not.mp h s).symm⟩⟩

theorem finrank_sections_le_one_of_algebraicDimension_zero (L : LineCocycle E X ι)
    (ha : algebraicDimension E X = 0) : finrank ℂ L.sections ≤ 1 :=
  finrank_le_of_rank_le (by simpa using L.rank_sections_le_one_of_algebraicDimension_zero ha)

end LineCocycle

open LineCocycle

/-- It is enough to test line cocycles indexed by the points of the manifold. -/
theorem algebraicDimension_eq_zero_iff_rank_sections_le_one :
    algebraicDimension E X = 0 ↔
      ∀ A : LineCocycle E X X, Module.rank ℂ A.sections ≤ 1 := by
  refine ⟨fun ha A ↦ A.rank_sections_le_one_of_algebraicDimension_zero ha, fun h ↦ ?_⟩
  apply (algebraicDimension_eq_zero_iff E X).mpr
  intro f
  obtain ⟨A,s,t,ht,rfl,_⟩ := exists_reduced_sections f
  obtain ⟨u,hu⟩ := rank_le_one_iff.mp (h A)
  obtain ⟨a,ha⟩ := hu s
  obtain ⟨b,hb⟩ := hu t
  have hb0 : b ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := ht.nonempty
    apply hx
    rw [← hb, e, zero_smul]
    rfl
  refine ⟨a / b, ((meromorphicQuotient_eq_constant_iff ht _).mpr ?_).symm⟩
  rw [← ha, ← hb, smul_smul, div_mul_cancel₀ _ hb0]

end ComplexGeometry
