module

import ComplexGeometry.Surface.Elliptic.DirectImage.FirstImage
import ComplexGeometry.Surface.Elliptic.DirectImage.StructureDuality
import ComplexGeometry.Curve.RiemannRoch.SectionBounds
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The irregularity and geometric genus over a curve of genus zero
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)

include f hb

/-- The first image line determines both dimensions even before contractions. -/
theorem finrank_cohomology_of_genus_zero :
    finrank ℂ (holomorphicCohomology E X 1) = (1 - structureEulerChar E X).toNat ∧
    finrank ℂ (holomorphicCohomology E X 2) = (structureEulerChar E X - 1).toNat := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  obtain ⟨R,_,h₁,h₂,hχ,_⟩ := exists_elliptic_firstImage_invariants
    f.holomorphic f.proper e c hd hc hg
  have hrr := R.riemannRoch
  rw [R.finrank_of_genus_zero hb,hb] at hrr
  rw [h₁,h₂,R.finrank_of_genus_zero hb,hb,hχ]
  omega

theorem plurigenus_one_of_genus_zero :
    plurigenus E X 1 = (structureEulerChar E X - 1).toNat := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,c,hd,hc,hg⟩ := f.exists_regularFiber
  exact (plurigenus_one_eq_finrank_second_of_elliptic f.holomorphic f.proper e c hd hc hg).trans
    (f.finrank_cohomology_of_genus_zero hb).2

end ComplexGeometry.IsEllipticFibration
