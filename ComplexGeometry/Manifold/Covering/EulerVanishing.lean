module

public import ComplexGeometry.Manifold.Covering.FiniteCover
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering

/-!
# Euler vanishing under unramified covers of compact complex manifolds
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [Nonempty Y] {p : Y → X}

/-- The degree is automatically finite and positive. -/
theorem eulerChar_eq_zero_iff_of_localDiffeomorph
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) :
    letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
    letI := ComplexManifold.finiteCWType Y 𝓘(ℂ,E) (n := ∞) (by simp)
    eulerChar Y = 0 ↔ eulerChar X = 0 := by
  let := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
  let := ComplexManifold.finiteCWType Y 𝓘(ℂ,E) (n := ∞) (by simp)
  obtain ⟨n,hn,hs⟩ := exists_finite_local_sheets hp
  have hc : IsCoveringMap p := isLocalHomeomorph_iff_isCoveringMap.mp hp.isLocalHomeomorph
  have h (x : X) : Nat.card ↥(p ⁻¹' {x}) = n := by
    obtain ⟨U,_,_,hx,_,hu⟩ := hs x
    obtain ⟨e,_⟩ := hu x hx
    exact (Nat.card_congr e.symm).trans (Nat.card_fin _)
  have hf : ∀ x, Finite ↥(p ⁻¹' {x}) := fun x ↦ Nat.finite_of_card_ne_zero ((h x).trans_ne hn.ne')
  have he : eulerChar Y = n * eulerChar X := eulerChar_eq_mul_of_isCoveringMap hc hf h
  change eulerChar Y = 0 ↔ eulerChar X = 0
  rw [he]
  exact mul_eq_zero_iff_left (Nat.cast_ne_zero.mpr hn.ne')

end ComplexGeometry
