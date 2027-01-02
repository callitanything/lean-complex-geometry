module

import ComplexGeometry.Surface.Bielliptic.Classification.Holonomy
import ComplexGeometry.Surface.Bielliptic.Group.Homology
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
public import Mathlib.GroupTheory.Torsion
import ComplexGeometry.Surface.Bielliptic.Classification.ProductQuotient
import ComplexGeometry.Surface.Bielliptic.Presentation.Cover
import ComplexGeometry.Surface.Bielliptic.Presentation.ProductCover
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Topology.Covering.Deck.CoverTower
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz

/-!
# The bi-elliptic type is determined by the fundamental group

The canonical order is the least finite index of an abelian subgroup.
The torsion in the abelianization recovers the other generator order.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Y] [ChartedSpace F Y]
  [IsManifold 𝓘(ℂ, F) ∞ Y]

namespace IsBiellipticSurface

theorem canonicalOrder_dvd_abelian_index (h : IsBiellipticSurface E X) (x : X)
    (H : Subgroup (FundamentalGroup X x)) [IsMulCommutative H] :
    canonicalOrder E X ∣ H.index := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  obtain ⟨m, d, π, _, hp, _⟩ := h.exists_product_cover
  obtain ⟨e⟩ := nonempty_fundamentalGroup_equiv_of_quotient hp.universal x
  have := (H.equivMapOfInjective e.toMonoidHom e.injective).isMulCommutative.mp inferInstance
  rw [← H.index_map_equiv e]
  exact hp.dvd_index _

theorem exists_least_abelian_index (h : IsBiellipticSurface E X) (x : X) :
    ∃ H : Subgroup (FundamentalGroup X x), IsMulCommutative H ∧
      H.index = canonicalOrder E X ∧ H.FiniteIndex ∧
      ∀ K : Subgroup (FundamentalGroup X x), IsMulCommutative K → K.FiniteIndex →
        H.index ≤ K.index := by
  obtain ⟨χ, _, hi, ⟨e⟩⟩ := h.exists_lattice_kernel x
  have hn := h.canonicalOrder_cases
  refine ⟨χ.ker, e.isMulCommutative.mpr inferInstance, hi, Subgroup.finiteIndex_iff.mpr
    (by omega), ?_⟩
  intro K hk hf
  rw [hi]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hf.index_ne_zero) (h.canonicalOrder_dvd_abelian_index x K)

theorem order_dvd_of_fundamentalGroup_equiv
    (h : IsBiellipticSurface E X) (k : IsBiellipticSurface F Y)
    {x : X} {y : Y} (e : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    canonicalOrder E X ∣ canonicalOrder F Y := by
  obtain ⟨K, hk, hi, _⟩ := k.exists_least_abelian_index y
  have := (K.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).isMulCommutative.mp hk
  rw [← hi, ← K.index_map_equiv e.symm]
  exact h.canonicalOrder_dvd_abelian_index _ _

theorem order_eq_of_fundamentalGroup_equiv
    (h : IsBiellipticSurface E X) (k : IsBiellipticSurface F Y)
    {x : X} {y : Y} (e : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    canonicalOrder E X = canonicalOrder F Y :=
  Nat.dvd_antisymm (h.order_dvd_of_fundamentalGroup_equiv k e)
    (k.order_dvd_of_fundamentalGroup_equiv h e.symm)

end IsBiellipticSurface

omit [ChartedSpace E X] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, E) ∞ X]
    [IsManifold 𝓘(ℂ, F) ∞ Y] in
theorem card_torsion_firstHomology_of_equiv [PathConnectedSpace X] [PathConnectedSpace Y]
    {x : X} {y : Y} (e : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    Nat.card (AddCommGroup.torsion (FirstHomology X)) =
      Nat.card (AddCommGroup.torsion (FirstHomology Y)) := by
  let f := ((firstHomologyEquivAbelianization x).trans e.abelianizationCongr.toAdditive).trans
    (firstHomologyEquivAbelianization y).symm
  rw [← f.map_torsion]
  exact (AddSubgroup.card_map_of_injective (f := f.toAddMonoidHom) f.injective).symm

theorem BiellipticData.IsPresentation.orders_eq_of_fundamentalGroup_equiv
    [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
    {n m r s : ℕ} {d : BiellipticData n m} {t : BiellipticData r s}
    {π : d.Product → X} {q : t.Product → Y}
    (h : d.IsPresentation E π) (k : t.IsPresentation F q)
    {x : X} {y : Y} (e : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    n = r ∧ m = s := by
  have := h.universal.surjective.pathConnectedSpace h.universal.continuous
  have := k.universal.surjective.pathConnectedSpace k.universal.continuous
  obtain ⟨hx, he⟩ := h.classify hE
  obtain ⟨hy, hf⟩ := k.classify hF
  have hn := he.symm.trans ((hx.order_eq_of_fundamentalGroup_equiv hy e).trans hf)
  refine ⟨hn, ?_⟩
  have ht : 0 < Nat.card (AddCommGroup.torsion (FirstHomology X)) := by
    obtain ⟨a⟩ := h.torsion
    rw [Nat.card_congr a.toEquiv]
    exact d.card_positive
  apply Nat.eq_of_mul_eq_mul_right ht
  rw [h.card_torsion, card_torsion_firstHomology_of_equiv e, k.card_torsion, hn]

end ComplexGeometry
