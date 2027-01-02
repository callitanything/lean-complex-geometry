module

import ComplexGeometry.Surface.ProjectivePlane.SectionBasis
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.LineBundle.Section.Differential.CenteredRatio
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
import ComplexGeometry.Surface.ProjectivePlane.BasePoint
import ComplexGeometry.Surface.ProjectivePlane.TransversePencil
import ComplexGeometry.Curve.Branch.BranchPair

/-!
# Existence, uniqueness and nonsingularity in each affine coordinate system
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (b : Basis (Fin 3) ℂ H.sections) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
include hu hp hij hik hjk

theorem existsUnique_affine_equations (a z : ℂ) :
    ∃! x : M, (b j).val x = a * (b i).val x ∧ (b k).val x = z * (b i).val x := by
  obtain ⟨hs,ht⟩ := independent_affine_equations b hij hik hjk a z
  obtain ⟨x,hx,_⟩ := exists_unique_transverse_of_degree_one hu hp hs ht
  have he (y : M) : ((b j).val y = a * (b i).val y ∧ (b k).val y = z * (b i).val y) ↔
      y = x := by
    rw [show y = x ↔ y ∈ ({x} : Set M) from mem_singleton_iff.symm,← hx]
    change _ ↔ (b j).val y - a * (b i).val y = 0 ∧ (b k).val y - z * (b i).val y = 0
    rw [sub_eq_zero,sub_eq_zero]
  exact ⟨x,(he x).mpr rfl,fun y ↦ (he y).mp⟩

theorem isLocalDiffeomorphAt_section_ratios {x : M} (hx : (b i).val x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun y ↦ ((b j).val y / (b i).val y,(b k).val y / (b i).val y)) x := by
  have hz (l : Fin 3) :
      (b l - ((b l).val x / (b i).val x) • b i : H.sections).val x = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ hx).symm
  obtain ⟨hs,ht⟩ := independent_affine_equations b hij hik hjk
    ((b j).val x / (b i).val x) ((b k).val x / (b i).val x)
  have hi := injective_pair_at_zero_of_degree_one hu hp hs ht (hz j) (hz k)
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  refine isLocalDiffeomorphAt_of_injective_pair e (H.contMDiffAt_div (b j) (b i) hx)
    (H.contMDiffAt_div (b k) (b i) hx) ?_
  intro v w hv
  apply hi
  apply Prod.ext
  · simp only [LinearMap.prod_apply,Function.prod,sectionDifferential_centered_ratio _ _ hx]
    exact congrArg ((b i).val x * ·) (congrArg Prod.fst hv)
  · simp only [LinearMap.prod_apply,Function.prod,sectionDifferential_centered_ratio _ _ hx]
    exact congrArg ((b i).val x * ·) (congrArg Prod.snd hv)

end ComplexGeometry.LineCocycle
