module

public import ComplexGeometry.Surfaces.InoueSurface

/-!
# Invariance of an Inoue presentation under biholomorphisms
-/

public section

open Function Topology
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]

theorem IsCompactComplexSurface.of_diffeomorph (h : IsCompactComplexSurface E X)
    (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) : IsCompactComplexSurface F Y := by
  have := h.hausdorff
  have := h.compact
  have := h.connected
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let L : E ≃L[ℂ] F := e.mfderivToContinuousLinearEquiv (by simp) x
  exact ⟨inferInstance, e.toHomeomorph.t2Space, e.toHomeomorph.compactSpace,
    e.surjective.connectedSpace e.continuous, L.toLinearEquiv.finrank_eq.symm.trans h.dimension⟩

theorem IsInoueSurface.of_diffeomorph (h : IsInoueSurface E X)
    (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) : IsInoueSurface F Y := by
  obtain ⟨hs,H,p,hH,hp,hd⟩ := h
  refine ⟨hs.of_diffeomorph e,H,e ∘ p,hH,?_,fun z ↦ (hd z).comp _ _ (e.isLocalDiffeomorph _)⟩
  exact
    { toIsQuotientMap := e.toHomeomorph.isQuotientMap.comp hp.toIsQuotientMap
      continuous_const_smul := hp.continuous_const_smul
      apply_eq_iff_mem_orbit := e.injective.eq_iff.trans hp.apply_eq_iff_mem_orbit
      disjoint := hp.disjoint }

end ComplexGeometry
