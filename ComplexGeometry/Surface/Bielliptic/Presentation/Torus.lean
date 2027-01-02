module

public import ComplexGeometry.Surface.EllipticBundle.Torus
public import ComplexGeometry.Surface.Bielliptic.Presentation.Cover
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Surface.Classification.CoverClasses
public import ComplexGeometry.Surface.EllipticBundle.Order
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar
public import ComplexGeometry.Algebra.GroupExtension.Central.SplitLattices
public import ComplexGeometry.Surface.EllipticBundle.Period.CommutativePeriods
public import ComplexGeometry.Surface.Kodaira.Ascent
public import ComplexGeometry.Torus.ProductTorus

/-!
# A torus cover of every bi-elliptic surface

This proves the converse to the recognition of nontrivial quotients of
compact complex tori. The connected canonical cover is already a torus.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

namespace IsBiellipticSurface

theorem canonicalRoot_isComplexTorus (h : IsBiellipticSurface E Y)
    {n : ℕ} {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
    (hd : n = canonicalOrder E Y) : IsComplexTorus E (CanonicalRoot s hn hs) := by
  have := h.1.hausdorff
  obtain ⟨ht, hb⟩ := h.canonicalRoot_four (s := s) (hn := hn) (hs := hs) hd
  exact (ht.isComplexTorus_iff h.1.dimension).mpr hb

theorem hasTorusCover (h : IsBiellipticSurface E Y) : HasTorusCover E Y := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  have ho := h.2.2.canonicalOrder_pos h.1.dimension
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨g, hg⟩
  have ht := h.canonicalRoot_isComplexTorus (s := s) (hs := hs) (hn := ho) rfl
  obtain ⟨L, _, _, π, hπ, hp⟩ := ht.hasTorusCover
  exact ⟨L, inferInstance, inferInstance, CanonicalRoot.base ∘ π,
    fun x ↦ (hπ x).comp _ _ (CanonicalRoot.isLocalDiffeomorph_base _),
    CanonicalRoot.surjective_base.comp hp⟩

theorem not_isComplexTorus (h : IsBiellipticSurface E Y) : ¬IsComplexTorus E Y := by
  have := h.1.hausdorff
  exact (h.hasTorusCover.isBiellipticSurface_iff h.1.dimension).mp h

omit [IsManifold 𝓘(ℂ, E) ∞ Y] in
theorem cover_cases [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] {π : X → Y}
    (h : IsBiellipticSurface E Y) (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    IsBiellipticSurface E X ∨ IsComplexTorus E X := by
  rcases h.of_compact_localDiffeomorph hπ with hb|⟨ht, h₄, _⟩
  · exact .inl hb
  · exact .inr ((ht.isComplexTorus_iff h.1.dimension).mpr h₄)

end IsBiellipticSurface

variable [T2Space Y]

theorem isBiellipticSurface_iff_torus_cover (hE : finrank ℂ E = 2) :
    IsBiellipticSurface E Y ↔ HasTorusCover E Y ∧ ¬IsComplexTorus E Y :=
  ⟨fun h ↦ ⟨h.hasTorusCover, h.not_isComplexTorus⟩,
    fun h ↦ (h.1.isBiellipticSurface_iff hE).mpr h.2⟩

theorem hasTorusCover_iff_torus_or_bielliptic (hE : finrank ℂ E = 2) :
    HasTorusCover E Y ↔ IsComplexTorus E Y ∨ IsBiellipticSurface E Y := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr ((h.isBiellipticSurface_iff hE).mpr)
  · exact fun h ↦ h.elim IsComplexTorus.hasTorusCover IsBiellipticSurface.hasTorusCover

theorem HasEllipticBundle.hasTorusCover_iff (h : HasEllipticBundle E Y)
    (hE : finrank ℂ E = 2) : HasTorusCover E Y ↔ firstBettiNumber Y ≠ 3 := by
  constructor
  · exact fun ht hb ↦ ht.not_isPrimaryKodairaSurface hE ⟨h.surface hE, hb, h⟩
  · intro hb
    rcases h.classification hE with hbi|hk|ht
    · exact hbi.hasTorusCover
    · exact (hb hk.2.1).elim
    · exact ht.hasTorusCover

end ComplexGeometry
