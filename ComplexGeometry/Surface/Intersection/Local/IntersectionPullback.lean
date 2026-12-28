module

public import ComplexGeometry.Manifold.Germ.GermPullback
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Local intersection algebras under a change of coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle
variable {E F ι κ : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {L : LineCocycle F N ι} {K : LineCocycle F N κ} (s : L.sections) (t : K.sections)
  {x : M} {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)

@[simp] theorem sectionGerm_pullback (x : M) :
    sectionGerm (L.pullbackSections hp s) x =
      holomorphicGerms.pullback (hp x) (sectionGerm s (p x)) :=
  rfl

/-- Pullback by a local biholomorphism is an isomorphism on local intersection algebras. -/
def intersectionAlgebraEquiv (he : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x) :
    IntersectionAlgebra s t (p x) ≃ₐ[ℂ]
      IntersectionAlgebra (L.pullbackSections hp s) (K.pullbackSections hp t) x :=
  holomorphicGerms.quotientPairEquiv (holomorphicGerms.pullbackEquiv he)
    (sectionGerm s (p x)) (sectionGerm t (p x))

theorem localIntersection_pullback (he : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x) :
    localIntersection (L.pullbackSections hp s) (K.pullbackSections hp t) x =
      localIntersection s t (p x) :=
  (intersectionAlgebraEquiv s t hp he).toLinearEquiv.finrank_eq.symm

end LineCocycle

end ComplexGeometry
