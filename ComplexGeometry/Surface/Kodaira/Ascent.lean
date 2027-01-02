module

import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
import ComplexGeometry.Surface.EllipticBundle.Tower
import ComplexGeometry.Algebra.GroupExtension.Central.NonabelianExtension
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Inoue.Upper.VerticalCommutator
import ComplexGeometry.Surface.Kodaira.Order
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryCriterion
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex

/-!
# Ascending the Kodaira classes through finite covers

Every finite-index subgroup of a primary Kodaira group is nonabelian.
A connected finite unramified cover of a primary surface is primary.
For a secondary surface the connected canonical cover permits the same
argument after a further cyclic lift.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : X → Y}

theorem IsPrimaryKodairaSurface.noncommutative_of_finiteIndex
    (h : IsPrimaryKodairaSurface E Y) (y : Y) {H : Type*} [Group H]
    (i : H →* FundamentalGroup Y y) (hi : i.range.FiniteIndex) :
    ¬IsMulCommutative H := by
  have := h.1.hausdorff
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h.2.2
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨e⟩ := t.fundamentalGroup y
  obtain ⟨hc, hd⟩ := t.firstBettiNumber_eq_three_iff.mp h.2.1
  apply noncommutative_of_central_finiteIndex t.displacement (t.central_of_trivial hc)
    hd t.torsionFree_vertical (e.toMonoidHom.comp i)
  rw [MonoidHom.range_comp]
  exact Subgroup.FiniteIndex.map_of_surjective _ e.surjective

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem IsPrimaryKodairaSurface.of_compact_localDiffeomorph
    (h : IsPrimaryKodairaSurface E Y) (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    IsPrimaryKodairaSurface E X := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.manifold
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hx : IsCompactComplexSurface E X :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, h.1.dimension⟩
  obtain ⟨hc, hf⟩ := finiteCovering_of_compact_localDiffeomorph hπ
  apply ((h.2.2.of_finite_cover h.1.dimension hπ hc hf).isPrimaryKodairaSurface_iff hx x).mpr
  constructor
  · exact Nat.eq_one_of_dvd_one (h.canonicalOrder_eq_one ▸ canonicalOrder_dvd_of_localDiffeomorph hπ)
  · have : Nonempty {z : X // π z = π x} := ⟨⟨x, rfl⟩⟩
    have := hf (π x)
    apply h.noncommutative_of_finiteIndex (π x)
      (FundamentalGroup.mapOfEq ⟨π, hc.continuous⟩ (rfl : π x = π x))
    rw [Subgroup.finiteIndex_iff, index_fundamentalGroup_map hc rfl]
    exact Nat.card_pos.ne'

theorem IsSecondaryKodairaSurface.of_compact_localDiffeomorph
    (h : IsSecondaryKodairaSurface E Y) (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    IsPrimaryKodairaSurface E X ∨ IsSecondaryKodairaSurface E X := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.compact
  have := h.1.manifold
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  have hd : 0 < canonicalOrder E X :=
    Nat.pos_of_dvd_of_pos (canonicalOrder_dvd_of_localDiffeomorph hπ) h.canonicalOrder_pos
  obtain ⟨Z, tz, cz, mz, p, hz, hk, hc, _, hs, hp, ho, _⟩ :=
    exists_cyclic_canonical_cover E X hd
  have hu : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (π ∘ p) :=
    fun z ↦ (hp z).comp _ _ (hπ _)
  obtain ⟨g, hg, hne⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨g, hg⟩
  obtain ⟨q, _, _, hq, _⟩ := CanonicalRoot.exists_cover_lift
    (s := s) (hn := h.canonicalOrder_pos) (hs := hne) rfl hu ho
  have hpZ : IsPrimaryKodairaSurface E Z :=
    IsPrimaryKodairaSurface.of_compact_localDiffeomorph
      (h.canonicalRoot_primary (s := s) (hn := h.canonicalOrder_pos) (hs := hne) rfl) hq
  by_cases hX : IsPrimaryKodairaSurface E X
  · exact .inl hX
  · exact .inr ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, h.1.dimension⟩,
      hX, Z, tz, cz, hpZ, p, hp, hs⟩

end ComplexGeometry
