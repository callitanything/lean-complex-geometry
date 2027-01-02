module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# A uniformizing parameter in the ring of holomorphic curve germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace holomorphicGerms

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {b : B} {f : B → ℂ}

/-- The preferred coordinate, viewed in the local ring of a smooth curve. -/
def parameter (b : B) : holomorphicGerms ℂ b := ofFun (contMDiffAt_curveParameter b)

@[simp] theorem value_parameter (b : B) : value (parameter b) = 0 :=
  curveParameter_self b

theorem parameter_dvd_iff (u : holomorphicGerms ℂ b) :
    parameter b ∣ u ↔ value u = 0 := by
  constructor
  · rintro ⟨v,rfl⟩
    simp
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  intro h
  have hn : curveOrderAt f b ≠ 0 := fun he ↦ (curveOrderAt_eq_zero hf).mp he h
  obtain ⟨g,hg,he⟩ := (natCast_le_curveOrderAt (n := 1) hf).mp
    (by simpa using (Order.one_le_iff_pos.mpr (pos_of_ne_zero hn)))
  refine ⟨ofFun hg, ?_⟩
  apply (ofFun_eq_iff hf ((contMDiffAt_curveParameter b).mul hg)).mpr
  filter_upwards [he] with y hy
  simpa using hy

theorem parameter_mul_eq_zero_iff (u : holomorphicGerms ℂ b) :
    parameter b * u = 0 ↔ u = 0 := by
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  refine ⟨fun he ↦ ?_, fun he ↦ by rw [he,mul_zero]⟩
  have hz := (ofFun_eq_iff ((contMDiffAt_curveParameter b).mul hf)
    (contMDiffAt_const (c := (0 : ℂ)))).mp he
  have hh : curveOrderAt (fun z ↦ curveParameter b z * f z) b = ⊤ :=
    curveOrderAt_eq_top.mpr hz
  rw [curveOrderAt_mul (contMDiffAt_curveParameter b) hf,
    curveOrderAt_curveParameter,ENat.add_eq_top] at hh
  apply (ofFun_eq_iff hf (contMDiffAt_const (c := (0 : ℂ)))).mpr
  exact curveOrderAt_eq_top.mp (hh.resolve_left (by simp))

theorem span_ofFun_eq_parameter_pow (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    (hn : curveOrderAt f b ≠ ⊤) :
    Ideal.span {ofFun hf} = Ideal.span {parameter b ^ (curveOrderAt f b).toNat} := by
  let n := (curveOrderAt f b).toNat
  obtain ⟨g,hg,hg',he⟩ := (curveOrderAt_eq_natCast (n := n) hf).mp
    (ENat.natCast_toNat hn).symm
  have hunit : IsUnit (ofFun hg) := (isUnit_iff _).mpr hg'
  have heq : ofFun hf = parameter b ^ n * ofFun hg := by
    apply Subtype.ext
    change (↑f : Germ (𝓝 b) ℂ) = (↑(curveParameter b) : Germ (𝓝 b) ℂ)^n * ↑g
    rw [← Germ.coe_pow,← Germ.coe_mul]
    exact Germ.coe_eq.mpr he
  rw [heq,Ideal.span_singleton_mul_right_unit hunit]

end holomorphicGerms

end ComplexGeometry
