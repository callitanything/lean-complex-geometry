module

public import ComplexGeometry.Manifold.Canonical.Cover.ComponentVolume
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering

/-!
# Euler characteristic of a connected component of a canonical root cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CanonicalRoot

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

/-- The degree on a connected component is the canonical order, even
when the frame used for the root cover has nonminimal degree. -/
theorem eulerChar_component :
    letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
    letI := ComplexManifold.finiteCWType (component a) 𝓘(ℂ,E) (n := ∞) (by simp)
    eulerChar (component a) = canonicalOrder E X * eulerChar X := by
  let := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
  let := ComplexManifold.finiteCWType (component a) 𝓘(ℂ,E) (n := ∞) (by simp)
  have hc (x : X) : Nat.card {y : component a // componentBase a y = x} =
      canonicalOrder E X :=
    (a.card_fiber_componentBase x).trans a.card_componentGroup_eq_canonicalOrder
  have hp : 0 < canonicalOrder E X := a.card_componentGroup_eq_canonicalOrder ▸
    Nat.card_pos (α := componentGroup a)
  have hf : ∀ x, Finite ↥(componentBase a ⁻¹' {x}) :=
    fun x ↦ Nat.finite_of_card_ne_zero ((hc x).trans_ne hp.ne')
  exact eulerChar_eq_mul_of_isCoveringMap a.isCoveringMap_componentBase hf hc

end ComplexGeometry.CanonicalRoot
