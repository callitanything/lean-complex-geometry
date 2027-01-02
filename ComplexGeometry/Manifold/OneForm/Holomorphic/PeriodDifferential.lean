module

import ComplexGeometry.Manifold.OneForm.Holomorphic.LocallyConstant
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Differentiating finite linear combinations of local period coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {J : Type*} {x : X} {g : X → J → ℂ}

theorem mvfderiv_sum_coordinates (c : J → ℂ) (s : Finset J)
    (hg : ∀ j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g y j) x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ ∑ j ∈ s, c j * g y j) x ∧
    mvfderiv 𝓘(ℂ,E) (fun y ↦ ∑ j ∈ s, c j * g y j) x =
      ∑ j ∈ s, c j • mvfderiv 𝓘(ℂ,E) (fun y ↦ g y j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contMDiffAt_const, mvfderiv_const _⟩
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk, ← smul_eq_mul (c k)]
    have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ c k • g y k) x :=
      (contMDiffAt_const (c := c k)).mul (hg k)
    refine ⟨hc.add ih.1, ?_⟩
    rw [mvfderiv_fun_add (hc.mdifferentiableAt (by simp))
      (ih.1.mdifferentiableAt (by simp)), mvfderiv_fun_const_smul, ih.2]

variable [Fintype J] {U : X → Opens X} {G : X → X → J → ℂ}
  [IsManifold 𝓘(ℂ,E) ∞ X] {α : J → holomorphicOneForms E X}

theorem locallyConstant_of_period_relation
    (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ G i y j) x)
    (ha : ∀ i j x, x ∈ U i → (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ G i y j) x)
    (c : J → ℂ) (hc : (∑ j, c j • α j) = 0) {i : X} (hi : x ∈ U i) :
    ∀ᶠ y in 𝓝 x, (∑ j, c j * G i y j) = ∑ j, c j * G i x j := by
  apply eventually_eq_of_mvfderiv_zero (E := E) (u := fun y ↦ ∑ j, c j * G i y j)
  filter_upwards [(U i).isOpen.eventually_mem hi] with y hy
  obtain ⟨hs,hd⟩ := mvfderiv_sum_coordinates c Finset.univ (g := G i) (fun j ↦ hg i j y hy)
  refine ⟨hs, hd.trans ?_⟩
  simp_rw [← ha i _ y hy]
  have he := congrArg (fun a : holomorphicOneForms E X ↦ a.val y) hc
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    Submodule.coe_zero, Pi.zero_apply] at he
  exact he

end ComplexGeometry
