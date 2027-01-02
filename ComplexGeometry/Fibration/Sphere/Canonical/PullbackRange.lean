module

import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.LineBundle.Picard.Pullback
public import ComplexGeometry.Curve.Sphere.Charts
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Counting the classes pulled back from the Riemann sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {p : M → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)

theorem RiemannSphere.countable_picardGroup :
    Countable (PicardGroup ℂ RiemannSphere) := by
  apply (show Function.Injective (fun b ↦ (degreeEquiv b).toAdd) from ?_).countable
  intro x y hxy
  apply degreeEquiv.injective
  exact congrArg Multiplicative.ofAdd hxy

/-- A countable set of vertical corrections to pullbacks still gives at
most countably many classes. -/
theorem RiemannSphere.countable_pullback_mul {T : Set (PicardGroup E M)}
    (hT : T.Countable) :
    {a | ∃ b : PicardGroup ℂ RiemannSphere, ∃ d ∈ T,
      a = PicardGroup.pullback hp b * d}.Countable := by
  let : Countable (PicardGroup ℂ RiemannSphere) := countable_picardGroup
  have hh := ((Set.to_countable (univ : Set (PicardGroup ℂ RiemannSphere))).prod hT).image
    (fun q : PicardGroup ℂ RiemannSphere × PicardGroup E M ↦ PicardGroup.pullback hp q.1 * q.2)
  convert hh using 1
  ext a
  simp [eq_comm]

end ComplexGeometry
