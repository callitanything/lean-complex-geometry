module

public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Torus.Betti
import ComplexGeometry.Surface.TorusCover.TorusBundle
import ComplexGeometry.Surface.EllipticBundle.Diagonal.Quotient
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import Mathlib.RingTheory.Finiteness.Prod
import ComplexGeometry.Manifold.Canonical.Cover.Homology
import ComplexGeometry.Surface.Hopf.PuncturedCover
import ComplexGeometry.Torus.FirstBetti

/-!
# Recognizing surface classes from unramified covers

For a surface covered by a torus the alternatives are a torus and a
bi-elliptic surface. Every allowed order in the latter branch is realized.
The converse construction of a torus cover from the elliptic bundle is
proved in `BiellipticTorus`. A compact surface covered by punctured complex
two-space belongs to class VII.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem IsEnriquesSurface.not_torsionFree_firstHomology (h : IsEnriquesSurface E Y) :
    ¬Module.IsTorsionFree ℤ (FirstHomology Y) := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  intro hfree
  have h₁ := canonicalOrder_eq_one_of_firstBettiNumber_eq_zero E Y
    (by rw [h.2.2]; decide) h.2.1
  exact (by decide : (2 : ℕ) ≠ 1) (h.2.2.symm.trans h₁)

variable [FiniteDimensional ℂ E] [T2Space Y]

theorem HasPuncturedCover.isClassVII [Nontrivial E] [CompactSpace Y] (h : HasPuncturedCover E Y)
    (hE : finrank ℂ E = 2) : IsClassVII E Y := by
  exact ⟨⟨inferInstance, inferInstance, inferInstance, h.connectedSpace, hE⟩,
    h.kodairaDimension_eq_bot hE.ge, h.firstBettiNumber_eq hE.ge⟩

namespace HasTorusCover

variable (h : HasTorusCover E Y) (hE : finrank ℂ E = 2)

include h hE in
theorem isBiellipticSurface_iff :
    IsBiellipticSurface E Y ↔ ¬IsComplexTorus E Y := by
  refine ⟨fun hb ↦ (h.firstBettiNumber_eq_two_iff hE).mp hb.2.1, fun ht ↦ ?_⟩
  exact ⟨⟨inferInstance, inferInstance, h.compactSpace, h.connectedSpace, hE⟩,
    h.firstBettiNumber_of_not_torus hE ht, h.hasEllipticBundle_of_not_torus hE ht⟩

include h hE in
theorem isBiellipticSurface_iff_order :
    IsBiellipticSurface E Y ↔ canonicalOrder E Y ≠ 1 :=
  (h.isBiellipticSurface_iff hE).trans (not_congr (h.isComplexTorus_iff hE))

include h hE in
theorem torus_or_bielliptic :
    (IsComplexTorus E Y ∧ firstBettiNumber Y = 4 ∧ canonicalOrder E Y = 1) ∨
    (IsBiellipticSurface E Y ∧ (canonicalOrder E Y = 2 ∨ canonicalOrder E Y = 3 ∨
      canonicalOrder E Y = 4 ∨ canonicalOrder E Y = 6)) := by
  by_cases ht : IsComplexTorus E Y
  · exact Or.inl ⟨ht, ht.firstBettiNumber_surface hE, ht.canonicalOrder_eq_one⟩
  · exact Or.inr ⟨(h.isBiellipticSurface_iff hE).mpr ht, h.canonicalOrder_of_not_torus hE ht⟩

include h hE in
theorem not_isPrimaryKodairaSurface : ¬IsPrimaryKodairaSurface E Y := by
  intro hp
  have hb := hp.2.1
  by_cases ht : IsComplexTorus E Y
  · rw [ht.firstBettiNumber_surface hE] at hb
    norm_num at hb
  · rw [h.firstBettiNumber_of_not_torus hE ht] at hb
    norm_num at hb

end HasTorusCover

/-- Realization of the bi-elliptic row of Table 10 by torus quotients. -/
theorem exists_bielliptic_of_torus_order_iff (n : ℕ) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
        (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
        HasTorusCover (ℂ × ℂ) Y ∧ IsBiellipticSurface (ℂ × ℂ) Y ∧
          canonicalOrder (ℂ × ℂ) Y = n) ↔
      n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · rintro ⟨Y, _, _, _, h, hb, rfl⟩
    have := hb.1.hausdorff
    have hd := hb.1.dimension
    exact h.canonicalOrder_of_not_torus hd ((h.isBiellipticSurface_iff hd).mp hb)
  · intro hn
    obtain ⟨Y, tY, cY, mY, _, _, _, h, he⟩ := (exists_surface_of_torus_order_iff n).mpr (.inr hn)
    exact ⟨Y, tY, cY, mY, h, (h.isBiellipticSurface_iff_order (by simp [finrank_prod])).mpr
      (by omega), he⟩

end ComplexGeometry
