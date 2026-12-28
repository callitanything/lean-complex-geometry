module

public import ComplexGeometry.Divisor.Meridian.DisjointFibreComplement
public import ComplexGeometry.Surface.Elliptic.Betti.PrimitiveFibreTorsion
public import ComplexGeometry.Surface.Elliptic.Equality.SimplePrimitiveEquality

/-!
# The Betti number after removing finitely many whole fibres
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)
  (hχ : structureEulerChar E X = 0)

include f hb ha hχ

/-- The removed fibres can include arbitrary multiple fibres, counted once. -/
theorem firstBettiNumber_delete_fibres (hm : IsRelativelyMinimal E p)
    {S : Set B} (hs : S.Finite) :
    firstBettiNumber ↥(p ⁻¹' Sᶜ) = firstBettiNumber X + (Nat.card S : ℕ∞) := by
  obtain ⟨_,_,_⟩ := f.base_properties
  obtain ⟨e,_⟩ := f.regular_genus
  let := infinite_curve B
  obtain ⟨c,hc⟩ := hs.exists_notMem
  obtain ⟨x,hx⟩ := f.surjective c
  exact firstBettiNumber_delete_of_equations e f.holomorphic.continuous hs
    (ι := fun b : S ↦ ↥(divisorComponents (fibreDivisorSection f.holomorphic b.val)) → X)
    (L := fun b : S ↦ primitiveFibreLine f.holomorphic f.surjective b.val)
    (fun b : S ↦ primitiveFibreSection f.holomorphic f.surjective b.val)
    (fun b ↦ f.isDefiningSection_of_euler_eq_zero hm hχ b.val)
    (fun b ↦ f.exists_primitiveFibre_exponent_of_genus_zero hb ha hχ b.val)
    (fun b ↦ f.connected b.val) ⟨x,show p x ∉ S by rwa [hx]⟩

end ComplexGeometry.IsEllipticFibration
