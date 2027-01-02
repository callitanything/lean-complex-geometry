module

import ComplexGeometry.Curve.AlgebraicDimension
import ComplexGeometry.Surface.AlgebraicDimension.One.EllipticFactor
import ComplexGeometry.Manifold.Modification.Descent
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Elliptic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Manifold.Meromorphic.Pullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Descent of the elliptic fibration through a holomorphic surjection
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {π : X → Y}

include f ha

/-- The curve map supplies the lower bound even before contraction. -/
theorem algebraicDimension_eq_one :
    algebraicDimension E X = 1 := by
  let := f.surjective.compactSpace f.holomorphic.continuous
  exact ha.antisymm (one_le_algebraicDimension_of_curve_map f.holomorphic f.surjective)

/-- In a holomorphic factorization, a surjective first factor preserves
connectedness of fibers and gives the required dimension bound. -/
theorem of_factorization (hπ : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π) (hs : Surjective π)
    {q : Y → B} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q) (he : q ∘ π = p) :
    IsEllipticFibration E q := by
  let := f.surjective.compactSpace f.holomorphic.continuous
  let := f.surjective.connectedSpace f.holomorphic.continuous
  let := hs.compactSpace hπ.continuous
  let := hs.connectedSpace hπ.continuous
  apply isEllipticFibration_of_algebraicDimension_le_one f.dimension
    ((algebraicDimension_le_of_surjective hπ hs).trans ha) hq
  intro b
  have hc := (f.connected b).image π hπ.continuous.continuousOn
  rwa [← he,preimage_comp,image_preimage_eq _ hs] at hc

theorem existsUnique_descend_of_fibers (hπ : IsModificationOffFinite E π)
    (h : ∀ x y, π x = π y → p x = p y) :
    ∃! q : Y → B, IsEllipticFibration E q ∧ q ∘ π = p := by
  obtain ⟨q,⟨hq,he⟩,_⟩ := hπ.existsUnique_descend f.holomorphic h
  exact ⟨q,⟨f.of_factorization ha hπ.holomorphic hπ.surjective hq he,he⟩,
    fun _ hr ↦ hπ.surjective.injective_comp_right (hr.2.trans he.symm)⟩

end ComplexGeometry.IsEllipticFibration
