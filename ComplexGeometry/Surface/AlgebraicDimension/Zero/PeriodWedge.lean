module

import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence
import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneForms
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.OneForm.Wedge
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Canonical.Ring.Torsion

/-!
# Top forms from a full period lattice in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (ha : algebraicDimension E X = 0)

open holomorphicOneForms

include ha

omit [T2Space X] [CompactSpace X] in
theorem wedge_ne_zero_of_linearIndependent (e : Basis (Fin 2) ℂ E)
    {α : Fin 2 → holomorphicOneForms E X} (hα : LinearIndependent ℂ α) :
    wedge e (α 0) (α 1) ≠ 0 := by
  intro he
  have h : wedge e (α 1) (α 0) = 0 := by rw [wedge_swap,he,neg_zero]
  obtain ⟨c,hc⟩ := (wedge_eq_zero_iff_smul ha e (hα.ne_zero 1)).mp h
  exact ((linearIndependent_fin2 (K := ℂ) (f := α)).mp hα).2 c hc

omit [T2Space X] in
theorem wedge_nowhere_zero_of_linearIndependent (e : Basis (Fin 2) ℂ E)
    (ht : 0 < canonicalOrder E X)
    {α : Fin 2 → holomorphicOneForms E X} (hα : LinearIndependent ℂ α) (x : X) :
    (wedge e (α 0) (α 1)).val x ≠ 0 := by
  have hk := (mem_trivialDegrees_iff_order_dvd E X (canonicalOrder E X)).mpr (dvd_refl _)
  exact nowhere_zero_of_torsion ht hk (wedge e (α 0) (α 1)).property
    (fun h ↦ wedge_ne_zero_of_linearIndependent ha e hα (Subtype.ext h)) x

theorem irregularity_le_two_of_full_periods (d : finrank ℂ E = 2) {q : ℕ}
    (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    q ≤ 2 := by
  obtain ⟨_,_,_,α,_,_,_,_,hα⟩ := exists_independent_period_lifts hq hb
  let : FiniteDimensional ℂ (holomorphicOneForms E X) :=
    finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero ha d
  have h := hα.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact h.trans (finrank_holomorphicOneForms_le_two ha d)

theorem exists_canonical_section_of_full_periods (d : finrank ℂ E = 2)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : 4 ≤ firstBettiNumber X) :
    ∃ s : canonicalPower E X 1, s ≠ 0 := by
  obtain ⟨_,_,_,α,_,_,_,_,hα⟩ := exists_independent_period_lifts hq (by norm_num; exact hb)
  exact ⟨_,wedge_ne_zero_of_linearIndependent ha (finBasisOfFinrankEq ℂ E d) hα⟩

end ComplexGeometry
