module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Contractions in a union of vertical strips
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

/-- A connected test space maps into a single strip. Contract the map to one
of its values by straight lines. -/
theorem homotopic_const_of_vertical_strips {X K : Type} [TopologicalSpace X]
    [TopologicalSpace K] [ConnectedSpace K] {A : Set ℝ}
    (e : X ≃ₜ ↥{p : ℝ × ℝ | p.1 ∉ A}) (f : C(K, X)) :
    ∃ y : X, f.Homotopic (ContinuousMap.const _ y) := by
  obtain ⟨k₀⟩ := (inferInstance : Nonempty K)
  let F : K → ℝ × ℝ := fun k ↦ (e (f k)).val
  have hF : Continuous F := continuous_subtypeVal.comp (e.continuous.comp f.continuous)
  let u : K → ℝ := fun k ↦ (F k).1
  have hu : Continuous u := continuous_fst.comp hF
  have hconv : Convex ℝ (Set.range u) := (isPreconnected_range hu).ordConnected.convex
  let H : unitInterval × K → ℝ × ℝ := fun p ↦
    (1 - (p.1 : ℝ)) • F p.2 + (p.1 : ℝ) • F k₀
  have hmem (p : unitInterval × K) : (H p).1 ∉ A := by
    have hh : (H p).1 ∈ Set.range u := by
      apply hconv (mem_range_self p.2) (mem_range_self k₀)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1
      · simp
    obtain ⟨k, hk⟩ := hh
    rw [← hk]
    exact (e (f k)).property
  have hH : Continuous H := by
    dsimp [H]
    fun_prop
  let H' : C(unitInterval × K, X) :=
    ⟨fun p ↦ e.symm ⟨H p, hmem p⟩, e.symm.continuous.comp (hH.subtype_mk _)⟩
  refine ⟨f k₀, ⟨⟨H', ?_, ?_⟩⟩⟩
  · intro k
    change e.symm ⟨H (0,k), hmem (0,k)⟩ = f k
    have hh : (⟨H (0,k), hmem (0,k)⟩ : ↥{p : ℝ × ℝ | p.1 ∉ A}) = e (f k) := by
      apply Subtype.ext
      simp [H, F]
    rw [hh, e.symm_apply_apply]
  · intro k
    change e.symm ⟨H (1,k), hmem (1,k)⟩ = f k₀
    have hh : (⟨H (1,k), hmem (1,k)⟩ : ↥{p : ℝ × ℝ | p.1 ∉ A}) = e (f k₀) := by
      apply Subtype.ext
      simp [H, F]
    rw [hh, e.symm_apply_apply]

end ComplexGeometry
