module

import ComplexGeometry.Sheaf.Comparison.Real.RealHolomorphic
import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientScalar
public import Mathlib.NumberTheory.Real.Irrational
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# Irrational multiples of rational degree-one classes
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open ANNS.AlgebraicTopology
open ANNS.ChapterII.OrderedCech.TopologicalComparison

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [PreconnectedSpace M] [T2Space M]

variable (E)

/-- An irrational real multiple of a nonzero rational class cannot become
rational after passage to holomorphic cohomology. -/
theorem eq_zero_of_irrational_smul_rationalToHolomorphic {r : ℝ} (hr : Irrational r)
    {x y : RationalCohomology M 1}
    (h : (r : ℂ) • rationalToHolomorphic E M 1 x = rationalToHolomorphic E M 1 y) :
    x = 0 ∧ y = 0 := by
  let q : ℚ →+ ℂ := (Rat.castHom ℂ).toAddMonoidHom
  let fst : ℚ × ℚ →ₗ[ℤ] ℚ := LinearMap.fst ℤ ℚ ℚ
  let snd : ℚ × ℚ →ₗ[ℤ] ℚ := LinearMap.snd ℤ ℚ ℚ
  let l : ℚ →ₗ[ℤ] ℚ × ℚ := LinearMap.inl ℤ ℚ ℚ
  let m : ℚ →ₗ[ℤ] ℚ × ℚ := LinearMap.inr ℤ ℚ ℚ
  let k : ℚ × ℚ →+ ℂ := (r : ℂ) • (q.comp fst.toAddMonoidHom) + q.comp snd.toAddMonoidHom
  have hk (a : ℚ × ℚ) : k a = (r : ℂ) * (a.1 : ℂ) + (a.2 : ℂ) := rfl
  have hi : Injective k := by
    apply (injective_iff_map_eq_zero k).mpr
    rintro ⟨u, v⟩ huv
    rw [hk] at huv
    have hr' : r * (u : ℝ) + (v : ℝ) = 0 := by
      have hh := congrArg Complex.re huv
      simpa using hh
    have hu : u = 0 := by
      by_contra hu
      have hir : Irrational (r * (u : ℝ)) := irrational_mul_ratCast_iff.mpr ⟨hu, hr⟩
      apply hir.ne_rat (-v)
      push_cast
      linarith
    subst u
    simp only [Rat.cast_zero, mul_zero, zero_add] at huv
    have hv : v = 0 := by exact_mod_cast huv
    simp [hv]
  have hreal (a : ℚ × ℚ) : (k a).im = 0 := by simp [hk]
  let ix : ANNS.AlgebraicTopology.SingularCohomology M (ℚ × ℚ) 1 :=
    ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
      (ANNS.SmallSingular.singular (TopCat.of M)) l 1 (rationalCohomologyEquiv M 1 x)
  let iy : ANNS.AlgebraicTopology.SingularCohomology M (ℚ × ℚ) 1 :=
    ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
      (ANNS.SmallSingular.singular (TopCat.of M)) m 1 (rationalCohomologyEquiv M 1 y)
  have hkl : k.comp l.toAddMonoidHom = (r : ℂ) • q := by ext a; simp [k, l, fst, snd, q]
  have hkm : k.comp m.toAddMonoidHom = q := by ext a; simp [k, m, fst, snd, q]
  have he : ix = iy := by
    apply injective_singularToHolomorphic_one E M k hi hreal
    dsimp [ix, iy]
    rw [singularToHolomorphic_coeff, singularToHolomorphic_coeff, hkl, hkm,
      singularToHolomorphic_smul]
    exact h
  have hproj : (q.comp fst.toAddMonoidHom).comp l.toAddMonoidHom = q := by
    ext a; rfl
  have hzero : (q.comp fst.toAddMonoidHom).comp m.toAddMonoidHom = 0 := by
    ext a; simp [q, fst, m]
  have hh := congrArg (singularToHolomorphic E M (q.comp fst.toAddMonoidHom) 1) he
  dsimp [ix, iy] at hh
  rw [singularToHolomorphic_coeff, singularToHolomorphic_coeff, hproj, hzero] at hh
  have hz : singularToHolomorphic E M (0 : ℚ →+ ℂ) 1 (rationalCohomologyEquiv M 1 y) = 0 := by
    rw [show (0 : ℚ →+ ℂ) = (0 : ℂ) • q by simp, singularToHolomorphic_smul, zero_smul]
  rw [hz] at hh
  have hx : x = 0 := by
    apply (injective_rationalToHolomorphic_one E M)
    rw [map_zero]
    exact hh
  subst x
  simp only [map_zero, smul_zero] at h
  exact ⟨rfl, (injective_rationalToHolomorphic_one E M) (h.symm.trans (map_zero _).symm)⟩

end ComplexGeometry
