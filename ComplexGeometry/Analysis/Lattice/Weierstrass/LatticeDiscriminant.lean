module

import ComplexGeometry.Analysis.Lattice.Weierstrass.Range
import ComplexGeometry.Analysis.Lattice.Weierstrass.Poles
import ComplexGeometry.Analysis.Lattice.Weierstrass.Cubic
import ComplexGeometry.Analysis.Residue.LogDerivativeSquare
public import ComplexGeometry.Fibration.Period.Discriminant.Polynomial
import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair

/-!
# Nonvanishing of the discriminant of a complex lattice
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

open scoped PeriodPair

/-- The differential equation rules out a singular cubic at a finite
preimage of its double root. -/
theorem discriminant_ne_zero_of_periodPair (P : PeriodPair) :
    P.g₂ ^ 3 - 27 * P.g₃ ^ 2 ≠ 0 := by
  intro hd
  obtain ⟨c,hc⟩ := exists_double_root_of_discriminant_eq_zero hd
  obtain ⟨a,ha,he⟩ := exists_weierstrassP_eq P c
  have h := P.analyticOnNhd_weierstrassP a ha
  have hf : AnalyticAt ℂ (fun z ↦ P.weierstrassP z - c) a := h.sub analyticAt_const
  have hg : ContinuousAt (fun z ↦ 4 * (P.weierstrassP z + 2 * c)) a :=
    continuousAt_const.mul (h.continuousAt.add continuousAt_const)
  apply ne_zero_of_deriv_sq_eq_mul hf (analyticOrderAt_weierstrassP_sub_ne_top P a c) hg _
    (sub_eq_zero.mpr he)
  filter_upwards [P.isClosed_lattice.isOpen_compl.mem_nhds ha] with z hz
  rw [deriv_sub_const,P.deriv_weierstrassP,P.derivWeierstrassP_sq z hz,hc]

theorem periodDiscriminant_ne_zero (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    periodDiscriminant (latticeSum L 4) (latticeSum L 6) ≠ 0 := by
  obtain ⟨P,rfl⟩ := exists_periodPair L
  rw [periodDiscriminant_eq]
  exact discriminant_ne_zero_of_periodPair P

end ComplexGeometry
