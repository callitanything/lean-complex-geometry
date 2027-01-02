module

import ComplexGeometry.Surface.Intersection.Equation.RankTwoQuotient
import ComplexGeometry.Surface.Intersection.Equation.WedgeDirection
import ComplexGeometry.Algebra.AlternatingForm.PlaneWedgeRank
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge

/-!
# A double point of a finite map has a transverse Jacobian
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

/-- When the second function is regular, it and the Jacobian are local parameters. -/
theorem injective_jacobian_of_length_le_two (hd : modelDifferential E ℂ g x ≠ 0) :
    Injective ((modelDifferential E ℂ g x).prod (modelDifferential E ℂ (chartWedge k f g x) x)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hw : modelDifferential E ℂ g x v = 0 := congrArg Prod.fst hv
  have h₁ : modelDifferential E ℂ f x v = 0 :=
    eq_zero_of_planeWedge_eq_zero k ((chartWedge_self k f g x).symm.trans hz) hd hw
  have h₂ : (modelDifferential E ℂ (chartWedge k f g x) x) v = 0 := congrArg Prod.snd hv
  by_contra hn
  obtain ⟨r,a,b,hr,ha,hb,hr0,hv',he⟩ :=
    exists_square_identity_of_length_le_two hf hg hf0 hg0 h e h₁ hw hn
  have hj := chartWedge_eq_zero_of_square k hf hg hr ha hb he hf0 hg0 hr0 hz h₁ hw hv' h₂
  rw [chartWedge_self] at hj
  exact hv' (eq_zero_of_planeWedge_eq_zero k hj hd hw)

end ComplexGeometry.holomorphicGerms
