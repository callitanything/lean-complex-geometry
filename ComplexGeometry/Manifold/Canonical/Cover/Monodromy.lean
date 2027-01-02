module

import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Topology.FiberBundle.Transport.Monodromy
public import Mathlib.GroupTheory.Abelianization.Defs
public import ComplexGeometry.Manifold.Canonical.Cover.Root
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Quotient
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex

/-!
# Monodromy of the connected canonical cover

A canonical bundle of order d determines a cyclic quotient of order d
of the fundamental group and hence of its abelianization. The kernel is
the fundamental group of the canonical cover.
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]
  {n : ℕ} {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}

namespace CanonicalRoot

theorem isQuotientCoveringMap_base :
    IsQuotientCoveringMap (base (s := s) (hn := hn) (hs := hs)) (rootsOfUnity n ℂ) := by
  have hfree : IsCancelSMul (rootsOfUnity n ℂ) (CanonicalRoot s hn hs) :=
    { right_cancel' := fun _ _ r h ↦ smul_injective r h }
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨isCoveringMap_base, surjective_base, inferInstance, hfree, ?_⟩
  intro x y
  rw [MulAction.mem_orbit_iff]
  refine ⟨fun h ↦ (existsUnique_smul h.symm).exists, ?_⟩
  rintro ⟨g, rfl⟩
  exact base_smul g y

theorem exists_monodromy [ConnectedSpace (CanonicalRoot s hn hs)] (y : Y) :
    ∃ (x : CanonicalRoot s hn hs) (χ : FundamentalGroup Y y →* rootsOfUnity n ℂ),
      x.base = y ∧ Surjective χ ∧ χ.ker.index = n ∧
      Nonempty (χ.ker ≃* FundamentalGroup (CanonicalRoot s hn hs) x) := by
  have := ChartedSpace.locallyPathConnectedSpace E (CanonicalRoot s hn hs)
  have : PathConnectedSpace (CanonicalRoot s hn hs) := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨x, he, χ, hχ, hk⟩ := exists_surjective_monodromy
    (isQuotientCoveringMap_base (s := s) (hn := hn) (hs := hs)) y
  refine ⟨x, χ, he, hχ, ?_⟩
  rw [hk]
  exact ⟨(index_fundamentalGroup_map isCoveringMap_base he).trans (card_fiber y),
    ⟨(MonoidHom.ofInjective (injective_fundamentalGroup_map isCoveringMap_base he)).symm⟩⟩

end CanonicalRoot

variable (E Y) [CompactSpace Y] [ConnectedSpace Y]

theorem exists_canonical_monodromy (h : 0 < canonicalOrder E Y) (y : Y) :
    ∃ χ : FundamentalGroup Y y →* rootsOfUnity (canonicalOrder E Y) ℂ, Surjective χ := by
  obtain ⟨f, hf, h₀⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨f, hf⟩
  let : ConnectedSpace (CanonicalRoot s h h₀) := CanonicalRoot.connectedSpace_of_order rfl
  obtain ⟨_, χ, _, hχ, _⟩ := CanonicalRoot.exists_monodromy (s := s) (hn := h) (hs := h₀) y
  exact ⟨χ, hχ⟩

theorem exists_abelianized_canonical_monodromy (h : 0 < canonicalOrder E Y) (y : Y) :
    ∃ χ : Group.Abelianization (FundamentalGroup Y y) →* rootsOfUnity (canonicalOrder E Y) ℂ,
      Surjective χ := by
  obtain ⟨χ, hχ⟩ := exists_canonical_monodromy E Y h y
  refine ⟨Group.Abelianization.lift χ, fun ζ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hχ ζ
  exact ⟨Group.Abelianization.of g, Group.Abelianization.lift_apply_of _ _⟩

theorem canonicalOrder_dvd_card_abelianization (h : 0 < canonicalOrder E Y) (y : Y) :
    canonicalOrder E Y ∣ Nat.card (Group.Abelianization (FundamentalGroup Y y)) := by
  obtain ⟨χ, hχ⟩ := exists_abelianized_canonical_monodromy E Y h y
  let : NeZero (canonicalOrder E Y) := ⟨h.ne'⟩
  rw [← Complex.card_rootsOfUnity (canonicalOrder E Y)]
  exact Subgroup.card_dvd_of_surjective hχ

theorem canonicalOrder_eq_one_of_perfect (h : 0 < canonicalOrder E Y) (y : Y)
    [Subsingleton (Group.Abelianization (FundamentalGroup Y y))] :
    canonicalOrder E Y = 1 := by
  apply Nat.dvd_one.mp
  simpa using canonicalOrder_dvd_card_abelianization E Y h y

theorem canonicalOrder_eq_one_of_simplyConnected [SimplyConnectedSpace Y]
    (h : 0 < canonicalOrder E Y) : canonicalOrder E Y = 1 := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨χ, hχ⟩ := exists_canonical_monodromy E Y h y
  let : NeZero (canonicalOrder E Y) := ⟨h.ne'⟩
  have hd := Subgroup.card_dvd_of_surjective hχ
  rw [Complex.card_rootsOfUnity] at hd
  apply Nat.dvd_one.mp
  simpa using hd

end ComplexGeometry
