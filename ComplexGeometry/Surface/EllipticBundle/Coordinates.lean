module

import ComplexGeometry.Manifold.FiberBundle.BundleChart
import ComplexGeometry.Topology.Map.LocalHomeomorphism.CoverPullback
import ComplexGeometry.Topology.Covering.Deck.CoverTower
public import Mathlib.Analysis.Convex.Contractible
public import ComplexGeometry.Fibration.RegularFiber.FiberCoordinate
public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Torus.TranslationProjection
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Covering.Deck
import ComplexGeometry.Torus.Basic

/-!
# A universal covering for an elliptic bundle over an elliptic curve

Over the universal base the coordinate in each elliptic fiber can be
chosen to depend continuously on the base point. Pulling back the covering
of the fiber then gives a universal covering by the product of two planes.
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- The complex torus of a lattice in a line. -/
abbrev EllipticQuotient (L : Submodule ℤ ℂ) := AddAction.orbitRel.Quotient L ℂ

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  (B F : Submodule ℤ ℂ) [DiscreteTopology B] [DiscreteTopology F]

/-- Coordinates on the bundle after pulling back to the complex line. -/
structure EllipticCoordinates (f : Y → EllipticQuotient B) where
  bundle : IsHolomorphicFiberBundle E ℂ ℂ (EllipticQuotient F) f
  coord : ℂ → EllipticQuotient F → Y
  continuous : Continuous (uncurry coord)
  hol : ∀ z, IsHolomorphicFiberCoordinate E ℂ f (translationProjection B z) (coord z)

variable {E B F} {f : Y → EllipticQuotient B}

theorem IsHolomorphicFiberBundle.nonempty_ellipticCoordinates
    (h : IsHolomorphicFiberBundle E ℂ ℂ (EllipticQuotient F) f) :
    Nonempty (EllipticCoordinates E B F f) := by
  obtain ⟨e, he, hr⟩ := h.exists_coordinates (isCoveringMap_translationProjection B).continuous
  exact ⟨⟨h, e, he, hr⟩⟩

namespace EllipticCoordinates

variable (t : EllipticCoordinates E B F f)

/-- The covering projection using the chosen fiber coordinates. -/
def proj (x : ℂ × ℂ) : Y := t.coord x.1 (translationProjection F x.2)

theorem base (x : ℂ × ℂ) : f (t.proj x) = translationProjection B x.1 :=
  (t.hol x.1).2.1 _

theorem vertical_eq_iff (z w u : ℂ) : t.proj (z, w) = t.proj (z, u) ↔ w - u ∈ F :=
  (t.hol z).injective.eq_iff.trans (translationProjection_eq_iff F)

theorem exists_fiber_preimage {z : ℂ} {y : Y} (hy : f y = translationProjection B z) :
    ∃ w, t.proj (z, w) = y := by
  obtain ⟨v, hv⟩ := (t.hol z).exists_preimage hy
  obtain ⟨w, rfl⟩ := (show Surjective (translationProjection F) from Quotient.mk_surjective) v
  exact ⟨w, hv⟩

theorem surjective : Surjective t.proj := by
  intro y
  obtain ⟨z, hz⟩ := (show Surjective (translationProjection B) from Quotient.mk_surjective) (f y)
  obtain ⟨w, hw⟩ := t.exists_fiber_preimage hz.symm
  exact ⟨(z, w), hw⟩

variable [IsZLattice ℝ F] [T2Space Y]

private theorem covering_coord : IsCoveringMap (uncurry t.coord) := by
  have := compactSpace_complexTorus F
  exact isCoveringMap_of_fiber_coordinates (isCoveringMap_translationProjection B)
    t.bundle.1.continuous t.continuous (fun z ↦ (t.hol z).2.1) (fun z ↦ (t.hol z).injective)
    (fun z _ hy ↦ (t.hol z).exists_preimage hy)

theorem quotient : IsQuotientCoveringMap t.proj (deck t.proj) := by
  have hp := isCoveringMap_id_prod (D := ℂ) (isCoveringMap_translationProjection F)
  have hs : Surjective (fun z : ℂ × ℂ ↦ (z.1, translationProjection F z.2)) := by
    rintro ⟨x, v⟩
    obtain ⟨w, rfl⟩ := (show Surjective (translationProjection F) from Quotient.mk_surjective) v
    exact ⟨(x, w), rfl⟩
  have ht : Surjective (uncurry t.coord) := by
    intro y
    obtain ⟨x, rfl⟩ := t.surjective y
    exact ⟨(x.1, translationProjection F x.2), rfl⟩
  exact isQuotientCoveringMap_comp_deck hp t.covering_coord hs ht

theorem fundamentalGroup (y : Y) : Nonempty (FundamentalGroup Y y ≃* deck t.proj) :=
  nonempty_fundamentalGroup_equiv_of_quotient t.quotient y

end EllipticCoordinates

end ComplexGeometry
