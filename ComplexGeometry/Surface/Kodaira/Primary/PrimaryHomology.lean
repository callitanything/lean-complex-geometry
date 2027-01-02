module

import ComplexGeometry.Algebra.GroupExtension.Central.SplitAbelianization
import ComplexGeometry.Algebra.Lattice.Complex.PlaneQuotient
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Topology.Homology.DegreeOne.Hurewicz
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Algebra.GroupExtension.Central.CentralRank
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Integral first homology of a primary Kodaira surface

The free part comes from two base periods and one fiber direction.
Divisibility of the commutator in the vertical lattice gives the cyclic
torsion summand.
-/

public section

open Function Module

namespace ComplexGeometry

theorem abelianization_central_lattice_extension
    {G : Type*} [Group G] {B F : Submodule ℤ ℂ}
    [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ B] [IsZLattice ℝ F]
    (i : Multiplicative F →* G) (hi : Injective i)
    (p : G →* Multiplicative B) (hp : Surjective p) (he : p.ker = i.range)
    (hc : p.ker ≤ Subgroup.center G) (hn : commutator G ≠ ⊥) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Additive (Group.Abelianization G) ≃+ (Fin 3 → ℤ) × ZMod m) := by
  obtain ⟨v, hv⟩ := exists_cyclic_derived_lattice_extension i p hp he hc
  have hne : v.toAdd ≠ 0 := by
    intro h
    apply hn
    rw [hv, show v = 1 from Multiplicative.ext h, map_one]
    exact bot_unique (Subgroup.zpowers_le.mpr (Subgroup.one_mem _))
  obtain ⟨e⟩ := split_abelianization_of_period i hi p hp he v.toAdd hv
  obtain ⟨m, hm, ⟨a⟩⟩ := exists_plane_quotient_equiv F v.toAdd hne
  have := ZLattice.module_free ℝ B
  have := ZLattice.module_finite ℝ B
  let b := finBasisOfFinrankEq ℤ (B × ℤ)
    (show finrank ℤ (B × ℤ) = 3 by
      rw [Module.finrank_prod, ZLattice.rank ℝ B, Complex.finrank_real_complex, Module.finrank_self])
  refine ⟨m, hm, ⟨?_⟩⟩
  exact ((e.trans ((AddEquiv.refl _).prodCongr a)).trans AddEquiv.prodAssoc.symm).trans
    (b.equivFun.toAddEquiv.prodCongr (AddEquiv.refl _))

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]

theorem IsPrimaryKodairaSurface.firstHomology (h : IsPrimaryKodairaSurface E Y) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (FirstHomology Y ≃+ (Fin 3 → ℤ) × ZMod m) := by
  have := h.1.connected
  have := h.1.hausdorff
  have := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace Y := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h.2.2
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨e⟩ := t.fundamentalGroup y
  obtain ⟨hc, hn⟩ := t.firstBettiNumber_eq_three_iff.mp h.2.1
  obtain ⟨m, hm, ⟨a⟩⟩ := abelianization_central_lattice_extension t.vertical
    t.vertical_injective t.displacement t.displacement_surjective t.ker_displacement
    (t.central_of_trivial hc) hn
  exact ⟨m, hm, ⟨((firstHomologyEquivAbelianization y).trans
    e.abelianizationCongr.toAdditive).trans a⟩⟩

end ComplexGeometry
