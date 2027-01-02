module

public import ComplexGeometry.Curve.Germ.CurveGermParameter
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Cancellation by a parameter and by a nonzero germ on a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace holomorphicGerms

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {b : B} {M : Type*} [AddCommGroup M] [Module (holomorphicGerms ℂ b) M]

theorem dvd_parameter_pow {u : holomorphicGerms ℂ b} (hu : u ≠ 0) :
    ∃ n : ℕ, u ∣ parameter b ^ n := by
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  have hn : curveOrderAt f b ≠ ⊤ := by
    intro he
    apply hu
    exact (ofFun_eq_iff hf (contMDiffAt_const (c := (0 : ℂ)))).mpr (curveOrderAt_eq_top.mp he)
  refine ⟨(curveOrderAt f b).toNat,Ideal.mem_span_singleton.mp ?_⟩
  rw [span_ofFun_eq_parameter_pow hf hn]
  exact Ideal.subset_span (mem_singleton _)

theorem injective_smul_of_parameter (h : Injective (fun v : M ↦ parameter b • v))
    {u : holomorphicGerms ℂ b} (hu : u ≠ 0) : Injective (fun v : M ↦ u • v) := by
  have hi (n : ℕ) : Injective (fun v : M ↦ parameter b ^ n • v) := by
    induction n with
    | zero => intro v w he; simpa using he
    | succ n ih =>
      intro v w he
      simp only [pow_succ',mul_smul] at he
      exact ih (h he)
  obtain ⟨n,a,ha⟩ := dvd_parameter_pow hu
  intro v w he
  apply hi n
  change u • v = u • w at he
  change parameter b ^ n • v = parameter b ^ n • w
  rw [ha,mul_comm,mul_smul,mul_smul,he]

end holomorphicGerms

end ComplexGeometry
