module

import ComplexGeometry.Topology.Lattice.LatticeCoordinates
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Continuous primitives of lattice cocycles on the complex line
-/

public section

open Set Function Filter
open scoped Topology BigOperators

namespace ComplexGeometry

private theorem locallyFinite_lattice_translates (B : Submodule ℤ ℂ)
    [DiscreteTopology B] (ρ : ℂ → ℝ) (hρ : HasCompactSupport ρ) :
    LocallyFinite (fun u : B ↦ support (fun z : ℂ ↦ ρ (z + u))) := by
  intro z
  let D : Set ℂ := Metric.closedBall z 1
  let C : Set ℂ := (fun p : ℂ × ℂ ↦ p.1 - p.2) '' (tsupport ρ ×ˢ D)
  have hD : IsCompact D := isCompact_closedBall z 1
  have hC : IsCompact C := (hρ.isCompact.prod hD).image (continuous_fst.sub continuous_snd)
  have hclosed : IsClosed (B : Set ℂ) := B.toAddSubgroup.isClosed_of_discreteTopology
  have hfin : {u : B | (u : ℂ) ∈ C}.Finite :=
    (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hC).finite_of_discrete
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z (by norm_num), ?_⟩
  apply hfin.subset
  intro u hu
  obtain ⟨w, hw, hw'⟩ := hu
  have hw'' : w + (u : ℂ) ∈ tsupport ρ := subset_tsupport _ hw
  have hwD : w ∈ D := Metric.ball_subset_closedBall hw'
  exact ⟨(w + u, w), ⟨hw'', hwD⟩, by simp⟩

theorem exists_continuous_lattice_primitive (B : Submodule ℤ ℂ)
    [DiscreteTopology B] [IsZLattice ℝ B]
    (a : B → ℂ → ℂ) (ha : ∀ u, Continuous (a u))
    (hc : ∀ (u v : B) z, a (u + v) z = a u (z + v) + a v z) :
    ∃ b : ℂ → ℂ, Continuous b ∧ ∀ (u : B) z, b (z + u) = b z + a u z := by
  classical
  obtain ⟨K, hK, hrep⟩ := exists_compact_lattice_representatives B
  obtain ⟨ρ, hρone, _, hρcompact, hρrange⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  have hLF := locallyFinite_lattice_translates B ρ hρcompact
  let w : B → ℂ → ℂ := fun u z ↦ (ρ (z + u) : ℂ)
  have hLFw : LocallyFinite (fun u ↦ support (w u)) := hLF.subset (by
    intro u z hz
    simpa [w, mem_support] using hz)
  have hLFna : LocallyFinite (fun u ↦ support (fun z ↦ w u z * a u z)) :=
    hLFw.subset (fun u ↦ support_mul_subset_left _ _)
  let S : ℂ → ℝ := fun z ↦ ∑ᶠ u : B, ρ (z + u)
  let N : ℂ → ℂ := fun z ↦ ∑ᶠ u : B, w u z * a u z
  have hS : Continuous S := continuous_finsum (fun u ↦ ρ.continuous.comp
    (continuous_id.add continuous_const)) hLF
  have hN : Continuous N := continuous_finsum (fun u ↦
    (Complex.continuous_ofReal.comp (ρ.continuous.comp (continuous_id.add continuous_const))).mul
      (ha u)) hLFna
  have hfs (z : ℂ) : HasFiniteSupport (fun u : B ↦ ρ (z + u)) := hLF.point_finite z
  have hwfs (z : ℂ) : HasFiniteSupport (fun u : B ↦ w u z) := hLFw.point_finite z
  have hnfs (z : ℂ) : HasFiniteSupport (fun u : B ↦ w u z * a u z) := hLFna.point_finite z
  have hpos (z : ℂ) : 0 < S z := by
    apply finsum_pos (fun u ↦ (hρrange _).1) ?_ (hfs z)
    obtain ⟨u, hu⟩ := hrep z
    refine ⟨u, ?_⟩
    have h := hρone hu
    change ρ (z + u) = 1 at h
    rw [h]
    norm_num
  have hS0 (z : ℂ) : (S z : ℂ) ≠ 0 := by exact_mod_cast (hpos z).ne'
  have hSshift (v : B) (z : ℂ) : S (z + v) = S z := by
    apply finsum_eq_of_bijective (Equiv.addRight v) (Equiv.addRight v).bijective
    intro u
    simp [add_comm, add_left_comm]
  have hNshift (v : B) (z : ℂ) : N (z + v) + (S z : ℂ) * a v z = N z := by
    rw [← hSshift v z]
    have hcS : (S (z + v) : ℂ) = ∑ᶠ u : B, w u (z + v) := by
      exact Complex.ofRealHom.toAddMonoidHom.map_finsum (hfs (z + v))
    rw [hcS, finsum_mul]
    have hfin : HasFiniteSupport (fun u : B ↦ w u (z + v) * a v z) :=
      (hwfs (z + v)).subset (support_mul_subset_left _ _)
    rw [← finsum_add_distrib (hnfs (z + v)) hfin]
    change (∑ᶠ u : B, (w u (z + v) * a u (z + v) + w u (z + v) * a v z)) =
      ∑ᶠ u : B, w u z * a u z
    apply finsum_eq_of_bijective (Equiv.addRight v) (Equiv.addRight v).bijective
    intro u
    have hw : w u (z + v) = w (u + v) z := by
      simp [w, add_comm, add_left_comm]
    rw [← mul_add, ← hc u v z, hw]
    rfl
  refine ⟨fun z ↦ -N z / S z, ?_, ?_⟩
  · exact hN.neg.div (Complex.continuous_ofReal.comp hS) hS0
  · intro u z
    change -N (z + u) / (S (z + u) : ℂ) = -N z / (S z : ℂ) + a u z
    rw [hSshift]
    have hd := hNshift u z
    have h0 := hS0 z
    field_simp
    linear_combination -hd

end ComplexGeometry
