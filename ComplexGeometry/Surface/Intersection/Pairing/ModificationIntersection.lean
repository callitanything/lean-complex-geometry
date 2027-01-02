module

import ComplexGeometry.Manifold.Modification.Regular
import ComplexGeometry.Surface.Intersection.Pairing.IntersectionDegree
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Euler.LineEulerPullback
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
import ComplexGeometry.Surface.Orientation.SurfaceDegree

/-!
# The integral intersection form under a modification with finite center
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti Singular
open scoped TauCeti.ComplexManifold

namespace IsModificationOffFinite

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y] [T2Space X]
  [CompactSpace X] [CompactSpace Y] [FiniteDimensional ℂ E] (hd : Module.finrank ℂ E = 2)
  {f : X → Y} (h : IsModificationOffFinite E f)

theorem mapFundamentalClass :
    (complexFundamentalOrientation X (r := 1) hd).mapFundamentalClass
      (real_dimension_of_complex (r := 1) hd) (⟨f,h.holomorphic.continuous⟩ : C(X,Y)) =
    (complexFundamentalOrientation Y (r := 1) hd).fundamentalClass
      (real_dimension_of_complex (r := 1) hd) :=
  mapFundamentalClass_of_regular hd hd _ h.holomorphic h.exists_regular_singleton

theorem surfaceIntersectionForm_pullback (a b :
    (TopCat.of Y).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    surfaceIntersectionForm X hd
      (TopCat.singularCohomologyMap (TopCat.ofHom (⟨f,h.holomorphic.continuous⟩ : C(X,Y))) 2 a)
      (TopCat.singularCohomologyMap (TopCat.ofHom (⟨f,h.holomorphic.continuous⟩ : C(X,Y))) 2 b) =
    surfaceIntersectionForm Y hd a b :=
  intersectionForm_of_regular hd hd _ h.holomorphic h.exists_regular_singleton a b

theorem intersectionNumber_pullback {ι κ : Type*}
    (L : LineCocycle E Y ι) (K : LineCocycle E Y κ) :
    (L.pullback h.holomorphic).intersectionNumber hd (K.pullback h.holomorphic) =
      L.intersectionNumber hd K := by
  rw [LineCocycle.intersectionNumber,LineCocycle.intersectionNumber,
    LineCocycle.eulerClass_pullback,LineCocycle.eulerClass_pullback,
    h.surfaceIntersectionForm_pullback]

end IsModificationOffFinite

end ComplexGeometry
