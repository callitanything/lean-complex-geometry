module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import ComplexGeometry.Surface.Intersection.Equation.CenteredPair
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.InnerProductSpace.Basic

/-! # A coordinate detecting the tangent line of a smooth plane branch -/

@[expose] public noncomputable section

open Function Module TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- A covector detecting a nonzero vector in the kernel of a surjective
covector completes it to an injective pair in complex dimension two. -/
theorem injective_pair_of_kernel_direction {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (a c : E →ₗ[ℂ] ℂ) (ha : Surjective a) (v : E) (hv : v ≠ 0)
    (hav : a v = 0) (hcv : c v ≠ 0) : Injective (c.prod a) := by
  let vk : a.ker := ⟨v,hav⟩
  have hvk : vk ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
  let : Nontrivial a.ker := ⟨vk,0,hvk⟩
  have hd : finrank ℂ a.ker = 1 := by
    have h := a.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ha,finrank_top,finrank_self,e.finrank_eq,finrank_prod] at h
    norm_num at h
    omega
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hcu : c u = 0 := congrArg Prod.fst hu
  have hau : a u = 0 := congrArg Prod.snd hu
  let uk : a.ker := ⟨u,hau⟩
  obtain ⟨r,hr⟩ := (finrank_eq_one_iff_of_ne_zero' vk hvk).mp hd uk
  have he : u = r • v := (congrArg Subtype.val hr).symm
  rw [he,map_smul,smul_eq_mul] at hcu
  have hr0 : r = 0 := (mul_eq_zero.mp hcu).resolve_right hcv
  simp [he,hr0]

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] {x : X}

/-- Two nontransverse smooth branches have one auxiliary coordinate
which is transverse to both. -/
theorem exists_coordinate_for_common_tangent (e : E ≃L[ℂ] ℂ × ℂ)
    (a b : E →ₗ[ℂ] ℂ) (ha : Surjective a) (hb : Surjective b)
    (hn : ¬ Injective (a.prod b)) :
    ∃ z : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x ∧ z x = 0 ∧
      Injective ((modelDifferential E ℂ z x).prod a) ∧
      Injective ((modelDifferential E ℂ z x).prod b) := by
  have hk : (a.prod b).ker ≠ ⊥ := fun h ↦ hn (LinearMap.ker_eq_bot.mp h)
  obtain ⟨v,hv,hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hv' : (a.prod b) v = 0 := hv
  have hav : a v = 0 := congrArg Prod.fst hv'
  have hbv : b v = 0 := congrArg Prod.snd hv'
  obtain ⟨z,hz,hz0,hzv⟩ := exists_centered_detect e x hvne
  exact ⟨z,hz,hz0,
    injective_pair_of_kernel_direction e.toLinearEquiv a _ ha v hvne hav hzv,
    injective_pair_of_kernel_direction e.toLinearEquiv b _ hb v hvne hbv hzv⟩

end ComplexGeometry
