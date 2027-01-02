module

import ComplexGeometry.Curve.Germ.CurveGermOrder
public import ComplexGeometry.Curve.Germ.CurveGermParameter
import ComplexGeometry.Curve.Germ.CurveGermLength

/-!
# A germ of bounded order in the kernel of finitely many linear tests
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace holomorphicGerms

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] {b : B}

theorem parameter_pow_succ_dvd_or (u : holomorphicGerms ℂ b) (d : ℕ) :
    parameter b ^ (d+1) ∣ u ∨ u ∣ parameter b ^ d := by
  by_cases hu : u = 0
  · exact Or.inl (hu ▸ dvd_zero _)
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  have hn : curveOrderAt f b ≠ ⊤ := by rwa [← curveOrder_ofFun hf,Ne,curveOrder_eq_top]
  rw [← Ideal.span_singleton_le_span_singleton, ← Ideal.span_singleton_le_span_singleton,
    span_ofFun_eq_parameter_pow hf hn, Ideal.span_singleton_le_span_singleton,
    Ideal.span_singleton_le_span_singleton]
  rcases le_or_gt (d+1) (curveOrderAt f b).toNat with h|h
  · exact Or.inl (pow_dvd_pow _ h)
  · exact Or.inr (pow_dvd_pow _ (Nat.le_of_lt_succ h))

/-- A linear test with at most d independent outputs cannot detect
all nonzero classes modulo the parameter to the power d+1. -/
theorem exists_dvd_parameter_pow_of_finrank_le {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (t : holomorphicGerms ℂ b →ₗ[ℂ] W)
    (d : ℕ) (hd : finrank ℂ W ≤ d) :
    ∃ u, t u = 0 ∧ u ∣ parameter b ^ d := by
  by_contra! hn
  let I : Ideal (holomorphicGerms ℂ b) := Ideal.span {parameter b ^ (d+1)}
  let q := (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have h : LinearMap.ker t ≤ LinearMap.ker q := by
    intro u hu
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ((parameter_pow_succ_dvd_or u d).resolve_right (hn u hu)))
  let g := (LinearMap.ker t).liftQ q h
  have hg : Surjective g := by
    intro y
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    exact ⟨Submodule.Quotient.mk u,rfl⟩
  have : FiniteDimensional ℂ (↥(holomorphicGerms ℂ b) ⧸ LinearMap.ker t) :=
    t.quotKerEquivRange.symm.finiteDimensional
  have hle := LinearMap.finrank_le_finrank_of_surjective hg
  rw [t.quotKerEquivRange.finrank_eq] at hle
  exact Nat.not_succ_le_self d ((finrank_parameter_pow b (d+1)).symm.le.trans
    (hle.trans ((Submodule.finrank_le _).trans hd)))

end holomorphicGerms

end ComplexGeometry
