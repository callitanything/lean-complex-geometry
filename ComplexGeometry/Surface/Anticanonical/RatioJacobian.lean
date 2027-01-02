module

import ComplexGeometry.Surface.Anticanonical.RatioLength
import ComplexGeometry.Surface.Intersection.Equation.CenteredJacobian
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine
public import ComplexGeometry.Surface.Intersection.Equation.ChartWedge

/-!
# The Jacobian of the pair of ratios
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
variable {a : M} {u : (H.power 2).sections}

/-- When the pencil itself is critical the second ratio and the Jacobian
give the coordinates. At a regular point use the first ratio instead. -/
theorem jacobian_parameters_with_square (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) {x : M} (hx : s.val x ≠ 0)
    (hz : chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x x = 0) :
    let f := fun y ↦ t.val y / s.val y
    let g := fun y ↦ u.val y / s.val y ^ 2
    Surjective (modelDifferential E ℂ (chartWedge k f g x) x) ∧
      (modelDifferential E ℂ f x ≠ 0 → Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) ∧
      (modelDifferential E ℂ f x = 0 → Injective ((modelDifferential E ℂ g x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) := by
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  have hf := H.contMDiffAt_div t s hx
  have hg := (H.power 2).contMDiffAt_div u (H.powSection s 2) (x := x) (pow_ne_zero 2 hx)
  apply holomorphicGerms.jacobian_parameters_of_centered_length k e hf hg
    (hf.sub contMDiffAt_const) (hg.sub contMDiffAt_const) _ hz
  exact finrank_ratio_pair_le_two hu hp ha hn hv _ _ hx _ _

end ComplexGeometry.LineCocycle
