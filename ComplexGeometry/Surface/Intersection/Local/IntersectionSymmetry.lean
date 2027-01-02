module

import ComplexGeometry.Curve.Germ.CurveRetraction
public import ComplexGeometry.Surface.Intersection.Local.LocalIntersection
import ComplexGeometry.Curve.Germ.CommonCurveCoordinate

/-!
# Symmetry of the intersection multiplicity of two smooth curve germs

The same ambient coordinate on both curves gives local retractions
in both directions. This includes tangencies and the case of coincident
germs, for which both orders are infinite.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E B C M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : B → M} {j : C → M} {b : B} {c : C}

variable [FiniteDimensional ℂ E]

theorem curveOrderAt_intersection_comm
    (hi : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ i b) (hei : Topology.IsEmbedding i)
    (hj : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ j c) (hej : Topology.IsEmbedding j)
    (hdi : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
    (hdj : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j c)) (he : i b = j c)
    {f g : M → ℂ} (hf : IsRegularEquationAt E (range j) f (i b))
    (hg : IsRegularEquationAt E (range i) g (j c)) :
    curveOrderAt (f ∘ i) b = curveOrderAt (g ∘ j) c := by
  obtain ⟨p,hp,hpi,hpj⟩ := exists_common_curve_coordinate hi hj hdi hdj he
  apply le_antisymm
  · obtain ⟨_,hr,hd,hq,hret⟩ := exists_local_curve_retraction hej he hp hpi hpj
    exact curveOrderAt_le_of_retraction hi hj he hf hg hr hd hq hret
  · have hp' : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ p (j c) := he ▸ hp
    obtain ⟨_,hr,hd,hq,hret⟩ := exists_local_curve_retraction hei he.symm hp' hpj hpi
    exact curveOrderAt_le_of_retraction hj hi he.symm hg hf hr hd hq hret

namespace IsSmoothHypersurface

variable {B C : Type} {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : B → M} {j : C → M} (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hei : Topology.IsEmbedding i)
  (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hej : Topology.IsEmbedding j)
  (D : IsSmoothHypersurface ℂ E (range j)) (A : IsSmoothHypersurface ℂ E (range i))

include hei hej in
theorem intersectionOrder_comm {b : B} {c : C}
    (hdi : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b))
    (hdj : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j c)) (he : i b = j c) :
    D.intersectionOrder hi b = A.intersectionOrder hj c := by
  have hf := (D.isDefiningSection).equation ((D.line).mem_domain (i b))
  have hg := (A.isDefiningSection).equation ((A.line).mem_domain (j c))
  rw [D.intersectionOrder_eq hi hf,A.intersectionOrder_eq hj hg]
  exact curveOrderAt_intersection_comm (hi b) hei (hj c) hej hdi hdj he hf hg

end IsSmoothHypersurface

end ComplexGeometry
