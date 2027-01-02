module

import ComplexGeometry.Surface.Intersection.Equation.TransverseJacobian
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge
import ComplexGeometry.Surface.Intersection.Equation.RankTwoQuotient

/-!
# Regularity of the Jacobian divisor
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
variable [FiniteDimensional ℂ E] (e : E ≃L[ℂ] ℂ × ℂ) (k : Basis (Fin 2) ℂ E)
  (hz : chartWedge k f g x x = 0)

include e hz hf0 hg0 h

theorem injective_jacobian_left_of_length_le_two (hd : modelDifferential E ℂ f x ≠ 0) :
    Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ (chartWedge k f g x) x)) := by
  have hz' : chartWedge k g f x x = 0 := by
    rw [chartWedge_swap,Pi.neg_apply,hz,neg_zero]
  have h' : finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hg,ofFun hf}) ≤ 2 := by
    rw [Ideal.span_pair_comm]
    exact h
  have : FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hg,ofFun hf}) := by
    rw [Ideal.span_pair_comm]
    infer_instance
  have hi := injective_jacobian_of_length_le_two hg hf hg0 hf0 h' e k hz' hd
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply (injective_iff_map_eq_zero _).mp hi v
  have hv' : modelDifferential E ℂ f x v = 0 := congrArg Prod.fst hv
  refine Prod.ext hv' ?_
  have h₁ : (modelDifferential E ℂ (chartWedge k f g x) x) v = 0 := congrArg Prod.snd hv
  change modelDifferential E ℂ (chartWedge k g f x) x v = 0
  have hn := ((contMDiffAt_chartWedge k hf hg).mdifferentiableAt (by simp)).hasMFDerivAt.neg
  rw [chartWedge_swap]
  exact (DFunLike.congr_fun hn.mfderiv v).trans
    ((congrArg Neg.neg h₁).trans neg_zero)

theorem surjective_jacobian_of_length_le_two :
    Surjective (modelDifferential E ℂ (chartWedge k f g x) x) := by
  have aux (p : E →ₗ[ℂ] ℂ) (hi : Injective (p.prod (modelDifferential E ℂ (chartWedge k f g x) x))) :
      Surjective (modelDifferential E ℂ (chartWedge k f g x) x) := by
    have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      e.toLinearEquiv.finrank_eq).mp hi
    intro z
    obtain ⟨v,hv⟩ := hs (0,z)
    exact ⟨v,congrArg Prod.snd hv⟩
  rcases differential_ne_zero_of_length_le_two hf hg hf0 hg0 h e with h₁ | h₂
  · exact aux _ (injective_jacobian_left_of_length_le_two hf hg hf0 hg0 h e k hz h₁)
  · exact aux _ (injective_jacobian_of_length_le_two hf hg hf0 hg0 h e k hz h₂)

end ComplexGeometry.holomorphicGerms
