module

import ComplexGeometry.Surface.ProjectivePlane.NetNonzero
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.ProjectivePlane.ThreeSections
import ComplexGeometry.LineBundle.Section.Differential.CenteredRatio
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
import ComplexGeometry.Surface.ProjectivePlane.Atlas
import ComplexGeometry.Surface.ProjectivePlane.FinitePencil
import ComplexGeometry.Surface.ProjectivePlane.NetEquations
import ComplexGeometry.Curve.Branch.BranchPair

/-!
# A finite fiber of a generated net of square one is a regular singleton
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)

theorem surjective_threeSectionMap_of_ne_zero (hu : H.intersectionNumber d H ≠ 0) :
    Surjective (threeSectionMap b h) := by
  intro p
  obtain ⟨i,hp⟩ := exists_mem_patch p
  have hs : (threeSectionMap b h ⁻¹' {p}).Nonempty := by
    rw [threeSectionMap_fiber b h hp]
    exact commonZeros_nonempty_of_ne_zero hu _ _
  exact hs

theorem regular_singleton_of_finite_threeSectionMap_fiber
    (hu : H.intersectionNumber d H = 1) (p : ProjectivePlane)
    (hf : (threeSectionMap b h ⁻¹' {p}).Finite) :
    ∃ x, threeSectionMap b h ⁻¹' {p} = {x} ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b h) x := by
  obtain ⟨i,hp⟩ := exists_mem_patch p
  have he := threeSectionMap_fiber b h hp
  rw [he] at hf
  obtain ⟨x,hx,hI⟩ := exists_unique_transverse_of_finite hu
    (H.dense_nonzero (net_equation_ne_zero b h (by omega : H.intersectionNumber d H ≠ 0) i _)) hf
  have hs := he.trans hx
  refine ⟨x,hs,?_⟩
  have hxp : threeSectionMap b h x = p := (show x ∈ threeSectionMap b h ⁻¹' {p} by rw [hs]; simp)
  have hn := (threeSectionMap_mem_affine b h i x).mp (hxp.symm ▸ hp)
  rw [← hxp,affine_threeSectionMap,ratios] at hI
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  have hd : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun y ↦ ratios i (fun j ↦ (b j).val y)) x := by
    refine isLocalDiffeomorphAt_of_injective_pair e
      (H.contMDiffAt_div (b (i.succAbove 0)) (b i) hn)
      (H.contMDiffAt_div (b (i.succAbove 1)) (b i) hn) ?_
    intro v w hv
    apply hI
    apply Prod.ext
    · simp only [LinearMap.prod_apply,Function.prod,sectionDifferential_centered_ratio _ _ hn]
      exact congrArg ((b i).val x * ·) (congrArg Prod.fst hv)
    · simp only [LinearMap.prod_apply,Function.prod,sectionDifferential_centered_ratio _ _ hn]
      exact congrArg ((b i).val x * ·) (congrArg Prod.snd hv)
  exact localDiffeomorphAt_congr_models
    (hd.comp _ _ (isLocalDiffeomorph_affine_symm i _)) (threeSectionMap_in_patch b h i hn)

end ComplexGeometry.LineCocycle
