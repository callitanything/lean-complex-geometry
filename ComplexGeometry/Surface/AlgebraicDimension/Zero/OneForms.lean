module

public import ComplexGeometry.Surface.OneForm.Wedge
import ComplexGeometry.Manifold.OneForm.Holomorphic.Ratio
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.LineBundle.Canonical.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension

/-!
# Holomorphic one-forms on a surface of algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  (ha : algebraicDimension E X = 0)

namespace holomorphicOneForms

variable (e : Basis (Fin 2) ℂ E) {α β : holomorphicOneForms E X}

include ha

/-- Vanishing of the canonical section detects dependence over the constants. -/
theorem wedge_eq_zero_iff_smul (hα : α ≠ 0) :
    wedge e α β = 0 ↔ ∃ c : ℂ, c • α = β := by
  constructor
  · intro h
    have he : wedge e β α = 0 := by rw [wedge_swap,h,neg_zero]
    exact exists_smul_of_cross hα ((wedge_eq_zero_iff e β α).mp he) ha
  · rintro ⟨c,rfl⟩
    rw [map_smul,wedge_self,smul_zero]

theorem ker_wedge_eq_span (hα : α ≠ 0) :
    LinearMap.ker (wedge e α) = Submodule.span ℂ {α} := by
  ext β
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton,wedge_eq_zero_iff_smul ha e hα]

end holomorphicOneForms

open holomorphicOneForms

variable (d : finrank ℂ E = 2)

include ha d

/-- BHPV IV.8.1(ii). Wedging with a single nonzero form has kernel
of rank one and image inside a line system of rank at most one. -/
theorem rank_holomorphicOneForms_le_two :
    Module.rank ℂ (holomorphicOneForms E X) ≤ 2 := by
  by_cases h : ∃ α : holomorphicOneForms E X, α ≠ 0
  · obtain ⟨α,hα⟩ := h
    let e := finBasisOfFinrankEq ℂ E d
    let u := wedge e α
    have hr : Module.rank ℂ (LinearMap.range u) ≤ 1 := by
      apply (Submodule.rank_le (LinearMap.range u)).trans
      rw [← canonicalLine_sections]
      exact LineCocycle.rank_sections_le_one_of_algebraicDimension_zero _ ha
    have hk : Module.rank ℂ (LinearMap.ker u) ≤ 1 := by
      unfold u
      rw [ker_wedge_eq_span ha e hα]
      simpa using rank_span_le (R := ℂ) ({α} : Set (holomorphicOneForms E X))
    have hs := LinearMap.lift_rank_range_add_rank_ker (R := ℂ)
      (M := holomorphicOneForms E X) (M' := canonicalPower E X 1) u
    rw [← Cardinal.lift_le.{0}, ← hs]
    simpa only [Cardinal.lift_ofNat,Cardinal.lift_one,one_add_one_eq_two] using
      add_le_add (Cardinal.lift_le.mpr hr) (Cardinal.lift_le.mpr hk)
  · have hs : Subsingleton (holomorphicOneForms E X) :=
      ⟨fun a b ↦ (not_exists_not.mp h a).trans (not_exists_not.mp h b).symm⟩
    simp

theorem finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero :
    FiniteDimensional ℂ (holomorphicOneForms E X) := by
  let : Module.Free ℂ (holomorphicOneForms E X) := Module.Free.of_divisionRing ℂ (holomorphicOneForms E X)
  exact Module.finite_of_rank_le_nat (n := 2) (by simpa using rank_holomorphicOneForms_le_two ha d)

theorem finrank_holomorphicOneForms_le_two :
    finrank ℂ (holomorphicOneForms E X) ≤ 2 :=
  finrank_le_of_rank_le (by simpa using rank_holomorphicOneForms_le_two ha d)

end ComplexGeometry
