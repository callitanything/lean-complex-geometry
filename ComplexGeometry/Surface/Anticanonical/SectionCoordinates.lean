module

import ComplexGeometry.Surface.Anticanonical.RatioJacobian
import ComplexGeometry.LineBundle.Section.Jacobian.RatioChart
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
import ComplexGeometry.Algebra.AlternatingForm.CovectorChange

/-!
# Local parameters for the global ramification section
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
variable {a : M} {u : (H.power 2).sections} {x : M}

theorem weightedJacobian_parameters (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (hx : s.val x ≠ 0)
    (hz : (weightedJacobian k s t u).val x = 0) :
    let f := fun y ↦ t.val y / s.val y
    let g := fun y ↦ u.val y / s.val y ^ 2
    Surjective (sectionDifferential (weightedJacobian k s t u) x) ∧
      (modelDifferential E ℂ f x ≠ 0 → Injective ((modelDifferential E ℂ f x).prod (sectionDifferential (weightedJacobian k s t u) x))) ∧
      (modelDifferential E ℂ f x = 0 → Injective ((modelDifferential E ℂ g x).prod (sectionDifferential (weightedJacobian k s t u) x))) := by
  have he := (weightedJacobian_zero_iff k s t u hx).mp hz
  obtain ⟨hs,ht,hg⟩ := jacobian_parameters_with_square hu hp ha hn hv k hx he
  let J := modelDifferential E ℂ (chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x) x
  have hd (p : E →ₗ[ℂ] ℂ) (hi : Injective (p.prod J)) :
      Injective (p.prod (sectionDifferential (weightedJacobian k s t u) x)) := by
    rw [sectionDifferential_weightedJacobian k s t u hx hz]
    intro v w h
    apply hi
    have h₁ : p v = p w := congrArg Prod.fst h
    have h₂ : s.val x ^ (2 + 2 : ℕ) * J v = s.val x ^ (2 + 2 : ℕ) * J w :=
      congrArg Prod.snd h
    exact Prod.ext h₁ (mul_left_cancel₀ (pow_ne_zero _ hx) h₂)
  refine ⟨?_,fun h ↦ hd _ (ht h),fun h ↦ hd _ (hg h)⟩
  rw [sectionDifferential_weightedJacobian k s t u hx hz]
  exact surjective_smul_covector hs (pow_ne_zero _ hx)

end ComplexGeometry.LineCocycle
