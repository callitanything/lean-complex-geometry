module

import ComplexGeometry.Fibration.Period.Discriminant.PeriodCoefficientScale
import ComplexGeometry.Analysis.Lattice.Weierstrass.LatticeScaling
import ComplexGeometry.Surface.Elliptic.Discriminant.DiscriminantDegree
public import ComplexGeometry.Surface.Elliptic.Period.PeriodData

/-!
# Local homotheties of all regular time lattices in the equality case
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration.PeriodData

open LineCocycle CategoryTheory

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} {f : IsEllipticFibration E p} (D : f.PeriodData)

theorem exists_flowDomain : ∃ i b, b ∈ verticalFlowDomain f.holomorphic D.R D.e i := by
  obtain ⟨_,b,hb,_⟩ := f.exists_regularFiber
  exact ⟨D.R.indexAt b,b,D.R.mem_domain b,(mem_regularValueOpen _ _ _ _).mpr hb⟩

/-- Fix one regular fiber and a chosen frame there. On a neighborhood
of any point, a nonzero holomorphic function rescales this one lattice
to the whole lattice of each regular fiber in the given local frame. -/
theorem exists_period_scale (hχ : structureEulerChar E X = 0) {i b j c : B}
    (hi : b ∈ verticalFlowDomain f.holomorphic D.R D.e i) (hj : c ∈ D.R.domain j) :
    ∃ a : B → ℂ, ∀ᶠ z in 𝓝 c,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ a z ∧ a z ≠ 0 ∧ z ∈ D.R.domain j ∧
      (z ∈ verticalFlowDomain f.holomorphic D.R D.e j →
        ∀ t : ℂ, a z * t ∈ timePeriods p (D.flow j) z ↔ t ∈ timePeriods p (D.flow i) b) := by
  have hd : D.R.degree = 0 := neg_eq_zero.mp (D.euler.symm.trans hχ)
  obtain ⟨a,ha⟩ := exists_period_coeff_scale D.s₄ D.s₆ (D.euler_eq_zero_iff.mp hχ) hd
    (i := i) hi.1 hj
  obtain ⟨hdi,hli⟩ := D.lattice hi
  refine ⟨a,?_⟩
  filter_upwards [ha,(D.R.domain j).isOpen.mem_nhds hj] with z hz hmem
  refine ⟨hz.1,hz.2.1,hmem,fun hj' ↦ ?_⟩
  obtain ⟨hdj,hlj⟩ := D.lattice hj'
  have h := hz.2.2
  rw [(D.sums i b hi).1,(D.sums i b hi).2,(D.sums j z hj').1,(D.sums j z hj').2] at h
  exact mem_scaled_lattice_of_latticeSum hz.2.1 h.1 h.2

end ComplexGeometry.IsEllipticFibration.PeriodData
