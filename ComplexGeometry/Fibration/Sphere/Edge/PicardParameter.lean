module

import ComplexGeometry.LineBundle.Exponential.Injection
import ComplexGeometry.Fibration.Sphere.Edge.FrameConsequences
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.LineBundle.Exponential.Class
public import ComplexGeometry.LineBundle.Picard.Chern
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Topology.Betti.Basic

/-!
# Uniqueness of the exponential parameter for vanishing first Betti number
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

include hβ in
theorem chernClass_eq_zero_iff_existsUnique_of_frame_edge_sphere (hb : bettiNumber X 1 = 0)
    (L : PicardGroup E X) :
    PicardGroup.chernClass L = 0 ↔
      ∃! c : ℂ, PicardGroup.exponentialClass (c • β) = L := by
  have hpos : 0 < Module.finrank ℂ (holomorphicCohomology E X 1) := by
    rw [finrank_holomorphicCohomology_one_of_frame_edge_sphere hp hsurj hc hβ]
    decide
  have : Module.Finite ℂ (holomorphicCohomology E X 1) := Module.finite_of_finrank_pos hpos
  have : Nontrivial (holomorphicCohomology E X 1) := Module.finrank_pos_iff.mp hpos
  have hne : β ≠ 0 := by
    intro hz
    obtain ⟨x, hx⟩ := exists_ne (0 : holomorphicCohomology E X 1)
    obtain ⟨c, he⟩ := exists_smul_eq_of_frame_edge_sphere hp hsurj hc hβ x
    apply hx
    simpa only [hz, smul_zero] using he.symm
  rw [chernClass_eq_zero_iff_of_frame_edge_sphere hp hsurj hc hβ]
  constructor
  · rintro ⟨c, hc'⟩
    refine ⟨c, hc', ?_⟩
    intro d hd
    apply smul_left_injective ℂ hne
    exact (PicardGroup.injective_exponentialClass_of_firstBetti_zero (E := E) hb)
      (hd.trans hc'.symm)
  · rintro ⟨c, hc', -⟩
    exact ⟨c, hc'⟩

end ComplexGeometry
