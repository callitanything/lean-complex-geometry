module

import ComplexGeometry.Sheaf.Module.Curve.CurveLocallyFree
import ComplexGeometry.Fibration.Sphere.Rank.PointSupport
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Rank.FreeTuple
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Sheaf.Module.Curve.CurveFreeTuple

/-!
# Local freeness of the first direct image of the structure sheaf over the sphere
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

/-- The first higher direct image is locally free, even over the critical values.
No Betti number hypothesis or choice of a fiber model is needed. -/
theorem isLocallyFree_holomorphicFirstDirectImage_sphere :
    (holomorphicFirstDirectImage hp).IsLocallyFree := by
  apply HolomorphicModule.isLocallyFree_of_hasNoPointSections
  · exact (isCoherent_structureSheaf (E := E) (M := X)).higherDirectImage
      hp hp.continuous.isProperMap 1
  · exact hasNoPointSections_holomorphicFirstDirectImage_sphere hp hsurj hc

theorem exists_freeTuple_holomorphicFirstDirectImage_sphere (b : RiemannSphere) :
    ∃ V : Opens RiemannSphere, b ∈ V ∧ ∃ (I : Type) (_ : Fintype I)
      (s : I → HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) V),
        HolomorphicModule.IsFreeTuple s := by
  apply HolomorphicModule.exists_freeTuple_of_hasNoPointSections
  · exact (isCoherent_structureSheaf (E := E) (M := X)).higherDirectImage
      hp hp.continuous.isProperMap 1
  · exact hasNoPointSections_holomorphicFirstDirectImage_sphere hp hsurj hc

end ComplexGeometry
