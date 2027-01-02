module

import ComplexGeometry.Surface.Cover.CharacteristicNumbers
import ComplexGeometry.Surface.Cover.RootEuler
public import ComplexGeometry.LineBundle.Root.Local
public import ComplexGeometry.LineBundle.Root.RootCover
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Adjunction.RiemannRochSubgroup
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Topology.Betti.Euler
import ComplexGeometry.LineBundle.Root.Cover.Euler
import ComplexGeometry.Surface.AlgebraicDimension.RiemannRoch

/-!
# Noether's equality for full cyclic covers
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.Root

open Module TauCeti

open scoped TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι : Type*} {L : LineCocycle E X ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (d : finrank ℂ E = 2)
  [ConnectedSpace X]

/-- Noether's equality transfers between a compact connected Hausdorff complex surface and its
full cyclic root cover when the line belongs to the Riemann–Roch subgroup. The model and surface
are in `Type` as in the canonical-square comparison. -/
theorem noether_eq_iff_of_mem (hd : L.picardClass ∈ PicardGroup.riemannRochSubgroup d) :
    canonicalSquare (L.Root s hn hs) d + topologicalEulerChar (L.Root s hn hs) =
        12 * structureEulerChar E (L.Root s hn hs) ↔
      canonicalSquare X d + topologicalEulerChar X = 12 * structureEulerChar E X :=
  noether_eq_iff_of_localDiffeomorph d d isLocalDiffeomorph_base hn card_fiber
    (structureEulerChar_eq_mul_of_mem d hd)

/-- Noether's equality transfers between a compact connected Hausdorff surface of algebraic
dimension two and its full cyclic root cover. The exponent may be any positive trivializing
exponent. The model and surface are in `Type` as in the canonical-square comparison. -/
theorem noether_eq_iff_of_algebraicDimension_two (ha : algebraicDimension E X = 2) :
    canonicalSquare (L.Root s hn hs) d + topologicalEulerChar (L.Root s hn hs) =
        12 * structureEulerChar E (L.Root s hn hs) ↔
      canonicalSquare X d + topologicalEulerChar X = 12 * structureEulerChar E X := by
  exact noether_eq_iff_of_mem d (by
    rw [riemannRochSubgroup_eq_top_of_algebraicDimension_two d ha]
    trivial)

omit [FiniteDimensional ℂ E] in
/-- Noether's equality transfers between a compact connected Hausdorff complex surface and its
full cyclic root cover when the line has vanishing integral first Chern class. The model and
surface are in `Type` as in the canonical-square comparison. -/
theorem noether_eq_iff_of_firstChern_eq_zero (hL : L.firstChern = 0) :
    canonicalSquare (L.Root s hn hs) d + topologicalEulerChar (L.Root s hn hs) =
        12 * structureEulerChar E (L.Root s hn hs) ↔
      canonicalSquare X d + topologicalEulerChar X = 12 * structureEulerChar E X := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  exact noether_eq_iff_of_localDiffeomorph d d isLocalDiffeomorph_base hn card_fiber
    (structureEulerChar_eq_mul hL)

end ComplexGeometry.LineCocycle.Root
