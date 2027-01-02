module

import ComplexGeometry.Surface.Intersection.Equation.LengthTwo
import ComplexGeometry.Surface.Intersection.Equation.IdealDifferential
import ComplexGeometry.Manifold.Product.ProductDifferential
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The equation ideal from a common tangent direction
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicGerms

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M}
variable {f g r u : M → ℂ}
variable (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
  (hf0 : f x = 0) (hg0 : g x = 0)
  [FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg})]
  (h : finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ≤ 2)

include hf0 hg0 h

/-- A direction killed by both differentials detects membership among
germs vanishing at the point. -/
theorem mem_pair_of_direction_eq_zero (hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x) (hr0 : r x = 0)
    {v : E} (hv : modelDifferential E ℂ f x v = 0) (hw : modelDifferential E ℂ g x v = 0)
    (hn : modelDifferential E ℂ r x v ≠ 0)
    (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x) (hu0 : u x = 0)
    (hz : modelDifferential E ℂ u x v = 0) :
    ofFun hu ∈ Ideal.span {ofFun hf,ofFun hg} := by
  have hi : ∀ a ∈ Ideal.span {ofFun hf,ofFun hg}, value a = 0 := by
    intro a ha
    obtain ⟨b,c,rfl⟩ := Ideal.mem_span_pair.mp ha
    simp [hf0,hg0]
  have ha : ofFun hr ∉ Ideal.span {ofFun hf,ofFun hg} :=
    fun he ↦ hn (differential_mem_span_pair hf hg hf0 hg0 hr he v hv hw)
  obtain ⟨c,hc⟩ := exists_smul_sub_mem_of_length_le_two hi h
    (b := ofFun hu) hr0 hu0 ha
  let A := fun _ : M ↦ c
  have hA : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x := contMDiffAt_const
  have hd := differential_mem_span_pair hf hg hf0 hg0 (hu.sub (hA.mul hr)) hc v hv hw
  have he : modelDifferential E ℂ (u - A * r) x v =
      modelDifferential E ℂ u x v - modelDifferential E ℂ (A * r) x v :=
    DFunLike.congr_fun (((hu.mdifferentiableAt (by simp)).hasMFDerivAt.sub
      ((hA.mul hr).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) v
  change modelDifferential E ℂ (u - A * r) x v = 0 at hd
  rw [he,modelDifferential_mul hA hr,hr0,hz,zero_mul,add_zero,sub_eq_zero] at hd
  have he' : c = 0 := (mul_eq_zero.mp hd.symm).resolve_right hn
  simpa [he'] using hc

theorem sq_mem_pair_of_direction (hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x) (hr0 : r x = 0)
    {v : E} (hv : modelDifferential E ℂ f x v = 0) (hw : modelDifferential E ℂ g x v = 0)
    (hn : modelDifferential E ℂ r x v ≠ 0) :
    (ofFun hr) ^ 2 ∈ Ideal.span {ofFun hf,ofFun hg} := by
  rw [sq]
  apply mem_pair_of_direction_eq_zero hf hg hf0 hg0 h hr hr0 hv hw hn (hr.mul hr)
  · simp [hr0]
  · simp [modelDifferential_mul hr hr,hr0]

end ComplexGeometry.holomorphicGerms
