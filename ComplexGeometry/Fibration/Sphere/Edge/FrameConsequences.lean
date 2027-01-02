module

import ComplexGeometry.Sheaf.Module.Rank.GlobalFrameDimension
import ComplexGeometry.Fibration.Sphere.Edge.FirstEdge
import ComplexGeometry.LineBundle.Exponential.Range
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
import ComplexGeometry.Curve.Sphere.Basic

/-!
# A basis of the first holomorphic cohomology group from an edge section
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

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

variable {β : holomorphicCohomology E X 1}
  (hβ : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp)
    (U := ⊤) (moduleCohomologyZero _ (holomorphicFirstEdge hp β)))

include hβ

omit [T2Space X] in
theorem exists_smul_eq_of_frame_edge_sphere (x : holomorphicCohomology E X 1) :
    ∃ c : ℂ, c • β = x := by
  have hi := (bijective_holomorphicFirstEdge_sphere hp hp.continuous.isProperMap hsurj hc).1
  obtain ⟨c, he⟩ := hβ.exists_smul_eq (holomorphicFirstEdge hp x)
  refine ⟨c, hi ?_⟩
  simpa only [map_smul] using he

omit [T2Space X] in
theorem finrank_holomorphicCohomology_one_of_frame_edge_sphere :
    Module.finrank ℂ (holomorphicCohomology E X 1) = 1 := by
  let e := LinearEquiv.ofBijective (holomorphicFirstEdge hp)
    (bijective_holomorphicFirstEdge_sphere hp hp.continuous.isProperMap hsurj hc)
  rw [LinearEquiv.finrank_eq e]
  exact hβ.finrank_eq_one

/-- This describes the kernel of the integral first Chern class,
without a choice of topology on the Picard group. -/
theorem chernClass_eq_zero_iff_of_frame_edge_sphere (L : PicardGroup E X) :
    PicardGroup.chernClass L = 0 ↔
      ∃ c : ℂ, PicardGroup.exponentialClass (c • β) = L := by
  rw [← PicardGroup.mem_range_exponentialClass_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_frame_edge_sphere hp hsurj hc hβ x
    exact ⟨c, congrArg PicardGroup.exponentialClass hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c • β, hc⟩

end ComplexGeometry
