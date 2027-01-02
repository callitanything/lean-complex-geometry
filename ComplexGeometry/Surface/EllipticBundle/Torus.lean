module

public import ComplexGeometry.Surface.EllipticBundle.Period.CommutativePeriods
public import ComplexGeometry.Torus.ProductTorus
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Topology.Lattice.LatticeCoordinates
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.FirstBetti
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Prod
public import ComplexGeometry.Surface.Classification.CoverClasses

/-!
# Holomorphic elliptic bundles with first Betti number four

The three alternatives for a bundle over an elliptic curve are determined
by the first Betti number. The rank-four case gives a complex torus,
including a biholomorphism from a lattice quotient.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

theorem HasEllipticBundle.compactSpace (h : HasEllipticBundle E Y) : CompactSpace Y := by
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨K, hK, hk⟩ := exists_compact_lattice_representatives B
  have := compactSpace_complexTorus F
  have he : uncurry t.coord '' (K ×ˢ Set.univ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x, rfl⟩ := t.surjective y
    obtain ⟨u, hu⟩ := hk x.1
    have hp : f (t.proj x) = translationProjection B (x.1 + u) :=
      (t.base x).trans (periodic_translationProjection B u.property _).symm
    obtain ⟨w, hw⟩ := t.exists_fiber_preimage hp
    exact ⟨(x.1 + u, translationProjection F w), ⟨hu, trivial⟩, hw⟩
  exact isCompact_univ_iff.mp (he ▸ (hK.prod isCompact_univ).image t.continuous)

theorem HasEllipticBundle.connectedSpace (h : HasEllipticBundle E Y) : ConnectedSpace Y := by
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  exact t.surjective.connectedSpace (t.continuous.comp
    (continuous_fst.prodMk ((isCoveringMap_translationProjection F).continuous.comp continuous_snd)))

variable [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]

theorem HasEllipticBundle.surface (h : HasEllipticBundle E Y) (hE : finrank ℂ E = 2) :
    IsCompactComplexSurface E Y :=
  ⟨inferInstance, inferInstance, h.compactSpace, h.connectedSpace, hE⟩

variable [FiniteDimensional ℂ E]

theorem HasEllipticBundle.isComplexTorus_iff (h : HasEllipticBundle E Y)
    (hE : finrank ℂ E = 2) : IsComplexTorus E Y ↔ firstBettiNumber Y = 4 := by
  refine ⟨fun ht ↦ ht.firstBettiNumber_surface hE, fun hb ↦ ?_⟩
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  obtain ⟨b, hc, he⟩ := t.exists_product_coordinates hb
  have hs : Surjective (t.shifted b) := by
    intro y
    obtain ⟨x, rfl⟩ := t.surjective y
    exact ⟨(x.1, x.2 - b x.1), by simp [EllipticCoordinates.shifted]⟩
  exact isComplexTorus_of_product_periods j B F hs (t.exists_fiberOrigin_shifted j hc) he

/-- For a holomorphic elliptic bundle over an elliptic curve with Hausdorff total surface,
first Betti numbers 2, 3 and 4 give a bielliptic surface, a primary Kodaira surface and a complex
torus, respectively. The conclusion `IsComplexTorus E Y` uses a finite-dimensional chart model.
Given `hE`, one can supply that instance with `Module.finite_of_finrank_eq_succ hE`. -/
theorem HasEllipticBundle.classification (h : HasEllipticBundle E Y)
    (hE : finrank ℂ E = 2) :
    IsBiellipticSurface E Y ∨ IsPrimaryKodairaSurface E Y ∨ IsComplexTorus E Y := by
  have hY := h.surface hE
  rcases h.firstBettiNumber_cases with h₂|h₃|h₄
  · exact .inl ⟨hY, h₂, h⟩
  · exact .inr (.inl ⟨hY, h₃, h⟩)
  · exact .inr (.inr ((h.isComplexTorus_iff hY.dimension).mpr h₄))

end ComplexGeometry
