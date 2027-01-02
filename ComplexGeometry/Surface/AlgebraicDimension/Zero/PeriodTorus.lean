module

import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodInverse
import ComplexGeometry.Surface.TorusCover.LatticeLifts
import ComplexGeometry.Surface.AlgebraicDimension.Zero.PeriodWedge
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Irregularity
import ComplexGeometry.Torus.FirstBetti
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence

/-!
# Tori in algebraic dimension zero with full periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

open holomorphicOneForms

/-- In algebraic dimension zero, two independent one-forms given by
lattice lifts give a torus if the canonical bundle has finite order. -/
theorem isComplexTorus_of_period_forms (ha : algebraicDimension E X = 0)
    (ht : 0 < canonicalOrder E X) (e : Basis (Fin 2) ℂ E)
    (b : Basis (Fin 4) ℝ (Fin 2 → ℂ)) {U : X → Opens X} {g : X → X → Fin 2 → ℂ}
    (hU : ∀ i, i ∈ U i)
    (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x)
    (hl : ∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (range b))
    {α : Fin 2 → holomorphicOneForms E X}
    (hα : ∀ i j x, x ∈ U i → (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x)
    (hi : LinearIndependent ℂ α) : IsComplexTorus E X := by
  apply isComplexTorus_of_lattice_lifts e.equivFun.symm.toContinuousLinearEquiv b g hU _ hl
  intro i
  apply isLocalDiffeomorphAt_of_planeWedge e
  · filter_upwards [(U i).isOpen.eventually_mem (hU i)] with y hy j using hg i j y hy
  have hw : planeWedge e ((α 0).val i).toLinearMap ((α 1).val i).toLinearMap ≠ 0 :=
    wedge_nowhere_zero_of_linearIndependent ha e ht hi i
  rw [hα i _ i (hU i),hα i _ i (hU i)] at hw
  exact hw

/-- The full period case uses no Kähler hypothesis or a priori
identification of the canonical bundle with the trivial line. -/
theorem isComplexTorus_of_algebraicDimension_zero_of_full_periods (d : finrank ℂ E = 2)
    (ha : algebraicDimension E X = 0) (ht : 0 < canonicalOrder E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : 4 ≤ firstBettiNumber X) :
    IsComplexTorus E X := by
  obtain ⟨b,_,_,α,hU,hg,hl,hα,hi⟩ := exists_independent_period_lifts hq (by norm_num; exact hb)
  exact isComplexTorus_of_period_forms ha ht (finBasisOfFinrankEq ℂ E d) b hU hg hl hα hi

/-- A criterion requiring only an upper bound on irregularity.
The lower bound follows from a rational pair of periods. -/
theorem isComplexTorus_iff_of_irregularity_le_two (d : finrank ℂ E = 2)
    (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 2) :
    IsComplexTorus E X ↔ 0 < canonicalOrder E X ∧ 4 ≤ firstBettiNumber X := by
  constructor
  · intro h
    exact ⟨by rw [h.canonicalOrder_eq_one]; exact Nat.one_pos, (h.firstBettiNumber_surface d).ge⟩
  · rintro ⟨ht,hb⟩
    have h := two_le_irregularity_of_algebraicDimension_zero ha ((by norm_num : (2 : ℕ∞) ≤ 4).trans hb)
    exact isComplexTorus_of_algebraicDimension_zero_of_full_periods d ha ht (hq.antisymm h) hb

end ComplexGeometry
