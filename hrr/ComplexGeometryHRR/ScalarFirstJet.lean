module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace IndexInterop

variable {n : ℕ} {X : Type*} {G : Type*} [AddCommGroup G] [Module ℂ G]
local notation "R" => EuclideanSpace ℝ (Fin n)

/-- Real-linear evaluation with complex scalar output, including the empty basis. -/
theorem coordinate_expansion (L : R →L[ℝ] ℂ) (z : R) :
    (∑ j, L (EuclideanSpace.single j 1) * (z j : ℂ)) = L z := by
  have he := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z)
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    Complex.real_smul, mul_comm] using he

/-- A linear function on multipliers killing the zero first jet is determined by
the unit and the coordinate functions, even if the chart is only given locally. -/
theorem scalar_rule (S : Submodule ℂ (X → ℂ)) (D : S →ₗ[ℂ] G)
    (s e : S) (he : ∀ x, e.val x = 1) (t : Fin n → S)
    (a : R) (i : R → X) (hi : ∀ᶠ z in 𝓝 a, ∀ j, (t j).val (i z) = (z j : ℂ))
    (hs : DifferentiableAt ℝ (s.val ∘ i) a)
    (kill : ∀ r : S, r.val (i a) = 0 → fderiv ℝ (r.val ∘ i) a = 0 → D r = 0) :
    D s = s.val (i a) • D e + ∑ j, fderiv ℝ (s.val ∘ i) a (EuclideanSpace.single j 1) •
      (D (t j) - (a j : ℂ) • D e) := by
  let L := fderiv ℝ (s.val ∘ i) a
  let r := s - s.val (i a) • e - ∑ j, L (EuclideanSpace.single j 1) • (t j - (a j : ℂ) • e)
  have eval : r.val ∘ i =ᶠ[𝓝 a] fun z ↦ s.val (i z) - s.val (i a) - L (z - a) := by
    filter_upwards [hi] with z hz
    dsimp only [r, Function.comp_apply]
    rw [← coordinate_expansion L (z - a)]
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, Submodule.coe_sum, Pi.sub_apply,
      Pi.smul_apply, Finset.sum_apply, he, hz, smul_eq_mul, mul_one, PiLp.sub_apply, Complex.ofReal_sub]
  have hzero : r.val (i a) = 0 := by
    simpa only [Function.comp_apply, sub_self, map_zero, sub_zero] using eval.eq_of_nhds
  have hd : fderiv ℝ (r.val ∘ i) a = 0 := by
    have hL : HasFDerivAt (fun z ↦ L (z - a)) L a := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        (L.hasFDerivAt.comp a ((hasFDerivAt_id (𝕜 := ℝ) a).sub_const a))
    have hv : HasFDerivAt (fun z ↦ s.val (i z) - s.val (i a) - L (z - a)) (L - L) a :=
      (hs.hasFDerivAt.sub_const _).sub hL
    exact (hv.congr_of_eventuallyEq eval).fderiv.trans (sub_self _)
  have hr := kill r hzero hd
  dsimp only [r] at hr
  simp only [map_sub, map_sum, map_smul, sub_eq_zero] at hr
  exact sub_eq_iff_eq_add'.mp hr

end IndexInterop
