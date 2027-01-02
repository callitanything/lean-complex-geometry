module

import ComplexGeometry.Topology.Betti.BettiCharacter
public import ANNS.ChapterI.UCTNatural
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Rational singular cohomology and vanishing Betti numbers

Evaluation on integral homology detects rational cohomology even
for spaces whose homology groups are not finitely generated.
-/

@[expose] public noncomputable section

open ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains

namespace ComplexGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The change from integral to rational coefficients on singular cochains. -/
def rationalize (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingularCohomology X ℤ n →ₗ[ℤ] SingularCohomology X ℚ n :=
  ordinaryCoefficientMap (simplices X) (fromInteger ℚ 1) n

theorem rationalize_pullback (f : C(Y,X)) (x : SingularCohomology X ℤ n) :
    rationalize Y n (singularPullback ℤ f n x) =
      singularPullback ℚ f n (rationalize X n x) :=
  (singularPullback_coeff f (fromInteger ℚ 1) n x).symm

theorem eval_rationalize (x : SingularCohomology X ℤ n) (z : IntegralHomology X n) :
    evalSingular X ℚ n (rationalize X n x) z = (evalSingular X ℤ n x z : ℚ) := by
  let K := integralSingularComplex X
  have h := congrArg (fun u ↦ u (ANNS.ChainCohomology.homologyQuotientEquiv K n z))
    (ANNS.DualHomology.iota_natural (K.sc n).f.hom (K.sc n).g.hom
      (ANNS.ChainCohomology.boundary_comp K n) (fromInteger ℚ 1) x)
  refine h.trans ?_
  change evalSingular X ℤ n x z • (1 : ℚ) = _
  rw [zsmul_eq_mul,mul_one]

theorem rationalize_eq_zero_iff (x : SingularCohomology X ℤ n) :
    rationalize X n x = 0 ↔ evalSingular X ℤ n x = 0 := by
  let e := singularCohomologyDivisibleEquiv X ℚ n
  rw [← e.map_eq_zero_iff]
  constructor
  · intro h
    ext z
    have he : (evalSingular X ℤ n x z : ℚ) = 0 :=
      (eval_rationalize x z).symm.trans (DFunLike.congr_fun h z)
    exact_mod_cast he
  · intro h
    ext z
    exact (eval_rationalize x z).trans (by simp only [h,LinearMap.zero_apply,Int.cast_zero])

theorem bettiNumber_eq_zero_iff_rationalCohomology (n : ℕ) :
    bettiNumber X n = 0 ↔ Subsingleton (SingularCohomology X ℚ n) := by
  let e := singularCohomologyDivisibleEquiv X ℚ n
  rw [bettiNumber_eq_zero_iff_no_character,e.toEquiv.subsingleton_congr]
  constructor
  · intro h
    have hzero (L : IntegralHomology X n →ₗ[ℤ] ℚ) : L = 0 := by
      have he := h ((Rat.castHom ℝ).toAddMonoidHom.comp L.toAddMonoidHom)
      ext z
      have hz : (L z : ℝ) = 0 := DFunLike.congr_fun he z
      exact_mod_cast hz
    exact ⟨fun L P ↦ (hzero L).trans (hzero P).symm⟩
  · intro h L
    ext z
    by_contra hn
    obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one ℚ
      (show L z ≠ 0 from hn)
    have hzero (A : Type) [AddCommGroup A] [m : Module ℤ A]
        (hs : Subsingleton (A →ₗ[ℤ] ℚ)) (g : A →+ ℚ) (a : A) : g a = 0 := by
      cases Subsingleton.elim (AddCommGroup.toIntModule A) m
      exact DFunLike.congr_fun (hs.elim g.toIntLinearMap 0) a
    exact one_ne_zero (hd.symm.trans (hzero _ h (d.toAddMonoidHom.comp L) z))

end ComplexGeometry
