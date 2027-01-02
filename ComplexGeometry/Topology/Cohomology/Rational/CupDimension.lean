module

import ComplexGeometry.Topology.Cohomology.Rational.RepeatedClass
import ComplexGeometry.Algebra.AlternatingForm.IsotropicProducts
import ComplexGeometry.Topology.Cohomology.Rational.CupKernel
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import ComplexGeometry.Topology.Cohomology.Rational.Cup
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank

/-!
# The cup relations forced by a small nondegenerate middle pairing
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open CategoryTheory Module

variable {X : Type} [TopologicalSpace X]

theorem rationalCupPairing_repeated_middle (μ : RationalHomology X 4)
    (x y z : RationalCohomology X 1) :
    (TopCat.of X).singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μ
      (rationalCup X 1 1 x y) (rationalCup X 1 1 y z) = 0 := by
  rw [TopCat.singularCupPairing_apply]
  have h := rationalCup_repeated_middle x y z
  unfold rationalCup at h ⊢
  erw [h]
  simp

theorem exists_pair_of_rationalCupPairing_nondegenerate
    (hb : firstBettiNumber X = 3) (hd : bettiNumber X 2 ≤ 5)
    (μ : RationalHomology X 4)
    (h : ((TopCat.of X).singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μ).Nondegenerate) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 := by
  obtain ⟨e⟩ := nonempty_rationalCohomology_basis_of_bettiNumber (X := X) (n := 1)
    (r := 3) (by simpa using hb)
  have hn : bettiNumber X 2 ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hd (by exact ENat.natCast_lt_top 5))
  let := (finiteDimensional_rationalHomology_iff X 2).mpr hn
  let := (finiteDimensional_rationalCohomology_iff X 2).mpr hn
  have hf : finrank ℚ (RationalCohomology X 2) ≤ 5 := by
    rw [bettiNumber_eq_finrank_rationalCohomology] at hd
    exact_mod_cast hd
  exact exists_pair_of_isotropic_cyclic_products e (isAlt_rationalCup_one X) h
    (rationalCupPairing_repeated_middle μ) hf

end ComplexGeometry
