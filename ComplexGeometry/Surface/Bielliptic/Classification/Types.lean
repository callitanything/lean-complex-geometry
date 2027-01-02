module

import ComplexGeometry.Algebra.AbelianGroup.SmallAdditive
import ComplexGeometry.Surface.Bielliptic.Classification.Invariant
import ComplexGeometry.Topology.Covering.Components.FundamentalEquiv
public import ComplexGeometry.Surface.Bielliptic.Classification.Index
public import ComplexGeometry.Surface.Bielliptic.Group.Type
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
import ComplexGeometry.Surface.Bielliptic.Classification.ProductQuotient
import ComplexGeometry.Surface.Bielliptic.Group.Homology
import ComplexGeometry.Surface.Bielliptic.Presentation.ProductCover

/-!
# Integral homology of the seven types and invariance under homotopy
-/

@[expose] public noncomputable section

open Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {n m : ℕ} {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

namespace BiellipticData

theorem card_coinvariants (d : BiellipticData n m) :
    Nat.card d.Coinvariants = rotationIndex n / m := by
  rw [← d.card_mul_order, Nat.mul_div_cancel_left _ d.positive]

namespace IsPresentation

variable {d : BiellipticData n m} {π : d.Product → Y} (h : d.IsPresentation E π)

include h

theorem firstHomology_two_one (hn : n = 2) (hm : m = 1) :
    Nonempty (FirstHomology Y ≃+ (Fin 2 → ℤ) × (ZMod 2 × ZMod 2)) := by
  obtain ⟨e⟩ := h.firstHomology
  obtain ⟨f⟩ := equiv_klein_of_two_smul d.Coinvariants
    (by rw [d.card_coinvariants, hn, hm]; decide) (d.two_smul_of_two hn)
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr f)⟩

theorem firstHomology_cyclic_torsion (ht : ¬(n = 2 ∧ m = 1)) :
    Nonempty (FirstHomology Y ≃+ (Fin 2 → ℤ) × ZMod (rotationIndex n / m)) := by
  obtain ⟨e⟩ := h.firstHomology
  have hp : rotationIndex n / m = 1 ∨ Nat.Prime (rotationIndex n / m) := by
    rcases d.admissible with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact (ht ⟨rfl, rfl⟩).elim
    all_goals decide
  obtain ⟨f⟩ := equiv_zmod_of_one_or_prime d.Coinvariants d.card_coinvariants hp
  exact ⟨e.trans ((AddEquiv.refl _).prodCongr f)⟩

end IsPresentation

end BiellipticData

/-- For a bi-elliptic surface these are the rotation and translation orders
in every product presentation. -/
def biellipticOrders (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] : ℕ × ℕ :=
  (canonicalOrder E Y, rotationIndex (canonicalOrder E Y) /
    Nat.card (AddCommGroup.torsion (FirstHomology Y)))

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem BiellipticData.IsPresentation.biellipticOrders_eq [T2Space Y]
    [FiniteDimensional ℂ E] (hE : finrank ℂ E = 2)
    {d : BiellipticData n m} {π : d.Product → Y} (h : d.IsPresentation E π) :
    biellipticOrders E Y = (n, m) := by
  have hp : 0 < Nat.card (AddCommGroup.torsion (FirstHomology Y)) := by
    obtain ⟨f⟩ := h.torsion
    rw [Nat.card_congr f.toEquiv]
    exact d.card_positive
  rw [biellipticOrders, (h.classify hE).2, ← h.card_torsion, Nat.mul_div_cancel _ hp]

namespace IsBiellipticSurface

theorem biellipticType (h : IsBiellipticSurface E Y) :
    BiellipticType (biellipticOrders E Y).1 (biellipticOrders E Y).2 := by
  have := h.1.hausdorff
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  obtain ⟨m, d, π, ht, hp, _⟩ := h.exists_product_cover
  rw [hp.biellipticOrders_eq h.1.dimension]
  exact ht

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X]
  [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]

theorem orders_eq_of_fundamentalGroup_equiv
    (h : IsBiellipticSurface E Y) (k : IsBiellipticSurface F X)
    {y : Y} {x : X} (e : FundamentalGroup Y y ≃* FundamentalGroup X x) :
    biellipticOrders E Y = biellipticOrders F X := by
  have := h.1.connected
  have := k.1.connected
  have := ChartedSpace.locallyPathConnectedSpace F X
  have := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  rw [biellipticOrders, biellipticOrders, h.order_eq_of_fundamentalGroup_equiv k e,
    card_torsion_firstHomology_of_equiv e]

theorem orders_eq_of_homotopyEquiv (h : IsBiellipticSurface E Y) (k : IsBiellipticSurface F X)
    (e : ContinuousMap.HomotopyEquiv Y X) :
    biellipticOrders E Y = biellipticOrders F X := by
  obtain ⟨y⟩ := h.1.connected.toNonempty
  exact h.orders_eq_of_fundamentalGroup_equiv k (fundamentalGroupEquivOfHomotopy e y)

end IsBiellipticSurface

theorem exists_bielliptic_orders_iff (n m : ℕ) :
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (ℂ × ℂ) X)
        (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X),
      IsBiellipticSurface (ℂ × ℂ) X ∧ biellipticOrders (ℂ × ℂ) X = (n, m)) ↔
    BiellipticType n m := by
  constructor
  · rintro ⟨X, _, _, _, h, he⟩
    simpa only [he] using h.biellipticType
  intro ht
  obtain ⟨X, _, _, _, d, π, h, hp, _⟩ := (exists_bielliptic_product_iff n m).mpr ht
  have := h.1.hausdorff
  exact ⟨X, _, _, _, h, hp.biellipticOrders_eq (by simp [finrank_prod])⟩

end ComplexGeometry
