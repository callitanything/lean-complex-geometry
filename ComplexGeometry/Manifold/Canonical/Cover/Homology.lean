module

import ComplexGeometry.Manifold.Canonical.Cover.Monodromy
import ComplexGeometry.Topology.Homology.DegreeOne.HomologyStructure
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified
public import ComplexGeometry.Topology.Betti.Basic
public import ComplexGeometry.Topology.Homology.Singular.SingularMap
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Topology.Covering.Homology.HomologyCover

/-!
# Canonical order detected by integral singular homology

The first homology of a connected canonical cover has image of index
the order of the canonical bundle. A torsion canonical bundle is trivial
when integral first homology vanishes.
-/

public section

open Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]

namespace CanonicalRoot

variable {n : ℕ} {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
  [ConnectedSpace (CanonicalRoot s hn hs)]

theorem exists_firstHomology_character :
    ∃ χ : Multiplicative (FirstHomology Y) →* rootsOfUnity n ℂ,
      Surjective χ ∧ χ.ker = AddSubgroup.toSubgroup
        (FirstHomology.map ⟨base (s := s) (hn := hn) (hs := hs), isCoveringMap_base.continuous⟩).range := by
  have := ChartedSpace.locallyPathConnectedSpace E (CanonicalRoot s hn hs)
  have : PathConnectedSpace (CanonicalRoot s hn hs) := PathConnectedSpace.of_locallyPathConnectedSpace
  exact exists_firstHomology_monodromy (isQuotientCoveringMap_base (s := s) (hn := hn) (hs := hs))

theorem index_firstHomology :
    (FirstHomology.map ⟨base (s := s) (hn := hn) (hs := hs), isCoveringMap_base.continuous⟩).range.index =
      n := by
  have := ChartedSpace.locallyPathConnectedSpace E (CanonicalRoot s hn hs)
  have : PathConnectedSpace (CanonicalRoot s hn hs) := PathConnectedSpace.of_locallyPathConnectedSpace
  let : NeZero n := ⟨hn.ne'⟩
  exact (index_firstHomology_map_of_abelian
    (isQuotientCoveringMap_base (s := s) (hn := hn) (hs := hs))).trans (Complex.card_rootsOfUnity n)

end CanonicalRoot

variable (E Y) [CompactSpace Y] [ConnectedSpace Y]

theorem exists_canonical_homology_character (h : 0 < canonicalOrder E Y) :
    ∃ χ : Multiplicative (FirstHomology Y) →* rootsOfUnity (canonicalOrder E Y) ℂ,
      Surjective χ := by
  obtain ⟨f, hf, h₀⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨f, hf⟩
  let : ConnectedSpace (CanonicalRoot s h h₀) := CanonicalRoot.connectedSpace_of_order rfl
  obtain ⟨χ, hχ, _⟩ := CanonicalRoot.exists_firstHomology_character (s := s) (hn := h) (hs := h₀)
  exact ⟨χ, hχ⟩

/-- The canonical order divides the cardinality of finite first homology.
The divisibility statement also uses the zero convention for infinite groups. -/
theorem canonicalOrder_dvd_card_firstHomology (h : 0 < canonicalOrder E Y) :
    canonicalOrder E Y ∣ Nat.card (FirstHomology Y) := by
  obtain ⟨χ, hχ⟩ := exists_canonical_homology_character E Y h
  let : NeZero (canonicalOrder E Y) := ⟨h.ne'⟩
  rw [← Complex.card_rootsOfUnity (canonicalOrder E Y)]
  change _ ∣ Nat.card (Multiplicative (FirstHomology Y))
  exact Subgroup.card_dvd_of_surjective hχ

theorem canonicalOrder_dvd_of_annihilates_firstHomology (h : 0 < canonicalOrder E Y) {k : ℕ}
    (hk : ∀ x : FirstHomology Y, k • x = 0) : canonicalOrder E Y ∣ k := by
  obtain ⟨χ, hχ⟩ := exists_canonical_homology_character E Y h
  let : NeZero (canonicalOrder E Y) := ⟨h.ne'⟩
  let ζ := (Complex.isPrimitiveRoot_exp _ h.ne').toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.val : ℂ) (canonicalOrder E Y) := Complex.isPrimitiveRoot_exp _ h.ne'
  obtain ⟨x, hx⟩ := hχ ζ
  have hx' : x ^ k = 1 := Multiplicative.toAdd.injective (hk x.toAdd)
  have he : ζ ^ k = 1 := by rw [← hx, ← map_pow, hx', map_one]
  apply hζ.dvd_of_pow_eq_one
  exact congrArg (fun u : rootsOfUnity _ ℂ ↦ (u.val : ℂ)) he

theorem canonicalOrder_eq_one_of_subsingleton_firstHomology [Subsingleton (FirstHomology Y)]
    (h : 0 < canonicalOrder E Y) : canonicalOrder E Y = 1 := by
  apply Nat.dvd_one.mp
  simpa using canonicalOrder_dvd_card_firstHomology E Y h

theorem canonicalOrder_eq_one_of_firstBettiNumber_eq_zero
    [Module.IsTorsionFree ℤ (FirstHomology Y)] (h : 0 < canonicalOrder E Y)
    (hb : firstBettiNumber Y = 0) : canonicalOrder E Y = 1 := by
  have := subsingleton_of_bettiNumber_eq_zero Y (n := 1) hb
  exact canonicalOrder_eq_one_of_subsingleton_firstHomology E Y h

end ComplexGeometry
