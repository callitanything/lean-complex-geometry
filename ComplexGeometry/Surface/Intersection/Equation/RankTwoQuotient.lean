module

import ComplexGeometry.Surface.Intersection.Equation.LengthTwoDirection
import ComplexGeometry.Surface.Intersection.Equation.CenteredPair
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Surface.Intersection.Equation.IdealDifferential

/-!
# Two equations of colength at most two on a complex surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicGerms

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M}
variable [IsManifold 𝓘(ℂ,E) ∞ M]
variable {f g : M → ℂ}
variable (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
  (hf0 : f x = 0) (hg0 : g x = 0)
  [FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg})]
  (h : finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ≤ 2)

include hf0 hg0 h

/-- At least one equation is regular. -/
theorem differential_ne_zero_of_length_le_two (e : E ≃L[ℂ] ℂ × ℂ) :
    modelDifferential E ℂ f x ≠ 0 ∨ modelDifferential E ℂ g x ≠ 0 := by
  by_contra! hzero
  obtain ⟨r,u,hr,hu,hr0,hu0,hi⟩ := exists_centered_pair e x
  obtain ⟨v,hv⟩ := hi.surjective (1,0)
  obtain ⟨w,hw⟩ := hi.surjective (0,1)
  have h₁ : modelDifferential E ℂ r x v = 1 := congrArg Prod.fst hv
  have h₂ : modelDifferential E ℂ u x v = 0 := congrArg Prod.snd hv
  have h₃ : modelDifferential E ℂ u x w = 1 := congrArg Prod.snd hw
  have he := mem_pair_of_direction_eq_zero hf hg hf0 hg0 h hr hr0
    (v := v) (by rw [hzero.1]; rfl) (by rw [hzero.2]; rfl)
    (h₁.trans_ne one_ne_zero) hu hu0 h₂
  exact one_ne_zero (h₃.symm.trans (differential_mem_span_pair hf hg hf0 hg0 hu he w
    (by rw [hzero.1]; rfl) (by rw [hzero.2]; rfl)))

/-- A function detecting a common tangent has square in the ideal.
Represent the ideal membership by a holomorphic identity. -/
theorem exists_square_identity_of_length_le_two {v : E} (e : E ≃L[ℂ] ℂ × ℂ)
    (hv : modelDifferential E ℂ f x v = 0) (hw : modelDifferential E ℂ g x v = 0)
    (hn : v ≠ 0) :
    ∃ r a b : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b x ∧
      r x = 0 ∧ modelDifferential E ℂ r x v ≠ 0 ∧
      r * r =ᶠ[𝓝 x] a * f + b * g := by
  obtain ⟨r,hr,hr0,hv'⟩ := exists_centered_detect e x hn
  have hm := sq_mem_pair_of_direction hf hg hf0 hg0 h hr hr0 hv hw hv'
  obtain ⟨u,w,he⟩ := Ideal.mem_span_pair.mp hm
  obtain ⟨a,ha,rfl⟩ := exists_rep u
  obtain ⟨b,hb,rfl⟩ := exists_rep w
  rw [sq] at he
  exact ⟨r,a,b,hr,ha,hb,hr0,hv',(ofFun_eq_iff (hr.mul hr)
    ((ha.mul hf).add (hb.mul hg))).mp he.symm⟩

end ComplexGeometry.holomorphicGerms
