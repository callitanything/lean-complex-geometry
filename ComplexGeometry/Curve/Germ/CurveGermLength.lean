module

public import ComplexGeometry.Curve.Germ.CurveGermParameter
public import ComplexGeometry.Surface.Intersection.Equation.LengthOne
public import ComplexGeometry.Algebra.LocalRing.PairLength

/-!
# Length and vanishing order on a smooth complex curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace holomorphicGerms

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {b : B} {f : B → ℂ}

theorem finiteDimensional_parameter_pow (b : B) (n : ℕ) :
    FiniteDimensional ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {parameter b ^ n}) := by
  induction n with
  | zero =>
    have : Subsingleton (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {parameter b ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    infer_instance
  | succ n ih =>
    let R := ↥(holomorphicGerms ℂ b)
    let t : R := parameter b
    let I : Ideal R := Ideal.span {t ^ n}
    let J : Ideal R := Ideal.span {t ^ (n+1)}
    let q := Ideal.Quotient.mkₐ ℂ J
    let m := q.toLinearMap.comp (LinearMap.mul ℂ R t)
    have hm : I.restrictScalars ℂ ≤ LinearMap.ker m := by
      intro u hu
      obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp (show u ∈ I from hu)
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change t * (t ^ n * v) ∈ J
      exact Ideal.mem_span_singleton.mpr ⟨v,by rw [pow_succ',mul_assoc]⟩
    have : FiniteDimensional ℂ (R ⧸ I) := ih
    let l : (R ⧸ I) →ₗ[ℂ] (R ⧸ J) := (I.restrictScalars ℂ).liftQ m hm
    let c := (Algebra.linearMap ℂ (R ⧸ J))
    apply FiniteDimensional.of_surjective (l.coprod c)
    intro w
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ J w
    obtain ⟨v,hv⟩ := (parameter_dvd_iff (u - algebraMap ℂ R (value u))).mpr
      (by rw [map_sub]; exact sub_self _)
    refine ⟨(Submodule.Quotient.mk v, value u),?_⟩
    change q (t*v) + algebraMap ℂ (R ⧸ J) (value u) = q u
    rw [show t*v = _ from hv.symm,map_sub,AlgHom.commutes,sub_add_cancel]

theorem finrank_parameter_pow (b : B) (n : ℕ) :
    finrank ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {parameter b ^ n}) = n := by
  have h1 : finrank ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {parameter b}) = 1 := by
    apply (finrank_quotient_eq_one_iff ?_).mpr
    · intro u hu
      exact Ideal.mem_span_singleton.mpr ((parameter_dvd_iff u).mpr hu)
    · intro u hu
      exact (parameter_dvd_iff u).mp (Ideal.mem_span_singleton.mp hu)
  have h0 (u : holomorphicGerms ℂ b) :
      Ideal.span {0,u} = Ideal.span {u} := Ideal.span_pair_comm.trans (Ideal.span_pair_zero _)
  induction n with
  | zero =>
    have : Subsingleton (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {parameter b ^ 0}) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    exact finrank_zero_of_subsingleton
  | succ n ih =>
    have hf := finiteDimensional_parameter_pow b (n+1)
    rw [pow_succ,← h0] at hf ⊢
    have hc (z : holomorphicGerms ℂ b) : 0 ∣ parameter b * z → 0 ∣ z := by
      simpa only [zero_dvd_iff] using (parameter_mul_eq_zero_iff z).mp
    rw [finrank_quotient_pair_mul _ _ _ ℂ hc,h0,h0,ih,h1]

theorem finiteDimensional_quotient_ofFun (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    (hn : curveOrderAt f b ≠ ⊤) :
    FiniteDimensional ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {ofFun hf}) := by
  rw [span_ofFun_eq_parameter_pow hf hn]
  exact finiteDimensional_parameter_pow _ _

theorem finrank_quotient_ofFun (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    (hn : curveOrderAt f b ≠ ⊤) :
    finrank ℂ (↥(holomorphicGerms ℂ b) ⧸ Ideal.span {ofFun hf}) = (curveOrderAt f b).toNat := by
  rw [span_ofFun_eq_parameter_pow hf hn,finrank_parameter_pow]

end holomorphicGerms

end ComplexGeometry
