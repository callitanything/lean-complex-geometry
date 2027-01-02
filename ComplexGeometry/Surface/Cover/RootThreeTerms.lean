module

import ComplexGeometry.Surface.Intersection.Pairing.Torsion
import ComplexGeometry.LineBundle.Root.Cover.Cohomology
import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.LineBundle.Section.Compact

/-!
# The first three cohomology dimensions under a connected root cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

omit [ConnectedSpace M] in
theorem finrank_holomorphicCohomology (q : ℕ) :
    finrank ℂ (holomorphicCohomology E (L.Root s hn hs) q) =
      ∑ i : Fin n, finrank ℂ ((L.power (-(i.val : ℤ))).cohomology q) := by
  exact (moduleCohomologyEquiv q (trivialModuleIso E (L.Root s hn hs))).finrank_eq.symm.trans
    (finrank_cohomology q)

variable [ConnectedSpace (L.Root s hn hs)]

/-- Multiplicativity in degrees zero through two, with no hypothesis on
cohomology in degrees greater than two. -/
theorem three_terms_eq_mul (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2) :
    (1 - (finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 2)) =
      n * (1 - (finrank ℂ (holomorphicCohomology E M 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E M 2)) := by
  have h : L.IsTorsion := ⟨n,hn,s,hs⟩
  have hz : (1 : ℤ) =
      ∑ i : Fin n, (finrank ℂ (L.power (-(i.val : ℤ))).sections : ℤ) := by
    have hv := finrank_cohomology (s := s) (hn := hn) (hs := hs) 0
    rw [((trivial E (L.Root s hn hs)).cohomologyZero.finrank_eq),
      (isTrivial_trivial _ _).finrank_eq_one] at hv
    simp_rw [fun i : Fin n ↦ (L.power (-(i.val : ℤ))).cohomologyZero.finrank_eq.symm]
    exact_mod_cast hv
  rw [finrank_holomorphicCohomology,finrank_holomorphicCohomology,Nat.cast_sum,Nat.cast_sum,
    hz,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  simp_rw [fun i : Fin n ↦ h.three_terms_power d ha (-(i.val : ℤ))]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← hz]

end ComplexGeometry.LineCocycle.Root
