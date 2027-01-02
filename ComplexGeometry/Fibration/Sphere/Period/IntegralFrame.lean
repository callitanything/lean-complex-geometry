module

import ComplexGeometry.Sheaf.Fiber.Reduced.ReducedValueFrame
import ComplexGeometry.Fibration.Sphere.Period.IntegralImage
public import ComplexGeometry.LineBundle.Sheaf.FrameCover
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicReducedValue
public import ComplexGeometry.Topology.Betti.Basic

/-!
# An integral frame when the first direct image is a line
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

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

variable {ι : Type*} (H : HolomorphicModule.FrameCover (holomorphicFirstDirectImage hp) ι)

include H in
/-- Once the first higher direct image is a line, the integral section
supplies a single frame on the entire sphere. -/
theorem exists_integralFrame_sphere (hb : bettiNumber X 2 = 0) :
    ∃ γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤,
      HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
        (U := ⊤) (moduleCohomologyZero _ (integralFirstToHolomorphic hp γ)) ∧
      ∀ b : RiemannSphere, holomorphicFirstReducedValue hp b
        (integralFirstToHolomorphic hp γ) ≠ 0 := by
  let a : RiemannSphere := Classical.choice (inferInstance : Nonempty RiemannSphere)
  obtain ⟨n, hn, x, γ, hx, he, hl, hg, hv⟩ :=
    exists_integralFirstToHolomorphic_sphere hp hsurj hc hb a
  refine ⟨γ, ?_, fun b ↦ (hv b).2.1⟩
  apply isFrame_of_localReducedValue_ne_zero hp
  · intro b
    exact ⟨H.domain (H.indexAt b.val), le_top, H.mem_domain b.val,
      H.frame (H.indexAt b.val), H.basis (H.indexAt b.val)⟩
  · intro b
    rw [localReducedValue_top]
    exact (hv b.val).2.1

end ComplexGeometry
