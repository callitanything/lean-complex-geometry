module

public import ComplexGeometry.Torus.Characters
public import ComplexGeometry.Torus.FirstBetti
public import ComplexGeometry.Algebra.Affine.InvariantDimension
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicRelations
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Canonical.Cover.Monodromy
public import ComplexGeometry.Surface.TorusCover.TorusAction
public import ComplexGeometry.Surface.TorusCover.TorusCoverOrder
public import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Torus.Deck
public import ComplexGeometry.Torus.Lift
public import ComplexGeometry.Torus.TranslationProjection

/-!
# Betti numbers of surfaces covered by tori

A surface covered by a torus has first Betti number four if it is a torus,
and two otherwise. This recovers the two numerical entries in Table 10
of Chapter VI of *Compact Complex Surfaces* under the covering hypothesis.
-/

public section

open Function Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]

local instance : ProperSpace E := FiniteDimensional.proper ℂ E

namespace CanonicalRoot

theorem firstBettiNumber_of_torus {n : ℕ} {s : canonicalPower E Y n}
    {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0} (h : IsComplexTorus E (CanonicalRoot s hn hs))
    (hE : finrank ℂ E = 2) (hn' : 1 < n) : firstBettiNumber Y = 2 := by
  have := h.hasTorusCover.connectedSpace
  obtain ⟨L, _, _, ⟨e⟩⟩ := h
  let : NeZero n := ⟨hn.ne'⟩
  let ζ := (Complex.isPrimitiveRoot_exp n hn.ne').toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.val : ℂ) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hne : ζ ≠ 1 := fun he ↦ hζ.ne_one hn' (by rw [he]; rfl)
  have hg (g : rootsOfUnity n ℂ) : ∃ k : ℕ, g = ζ ^ k := by
    obtain ⟨k, _, hk⟩ := exists_pow_eq_rootsOfUnity hζ g
    exact ⟨k, hk⟩
  obtain ⟨A, b, hd, hf, hb⟩ := exists_linear_part_of_cyclic_torus_quotient L e
    isQuotientCoveringMap_base ζ hne hg (isLocalDiffeomorph_smul ζ)
    volume.property value_ne_zero (powerPullback_volume_smul ζ)
  rw [hb, finrank_invariant_functionals_of_no_fixed_point hE A b hf (hd.trans_ne (hζ.ne_one hn'))]
  norm_num

end CanonicalRoot

namespace HasTorusCover

variable (h : HasTorusCover E Y) (hE : finrank ℂ E = 2)

include h hE in
theorem firstBettiNumber_of_not_torus (ht : ¬IsComplexTorus E Y) :
    firstBettiNumber Y = 2 := by
  have hn := h.canonicalOrder_pos
  have hne := mt (h.isComplexTorus_iff hE).mpr ht
  obtain ⟨f, hf, h₀⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨f, hf⟩
  apply CanonicalRoot.firstBettiNumber_of_torus (s := s) (hn := hn) (hs := h₀)
    (h.canonicalRoot_isComplexTorus hE rfl) hE
  omega

include h hE in
theorem firstBettiNumber_eq_four_iff :
    firstBettiNumber Y = 4 ↔ IsComplexTorus E Y := by
  refine ⟨fun hb ↦ ?_, fun ht ↦ ht.firstBettiNumber_surface hE⟩
  by_contra ht
  rw [h.firstBettiNumber_of_not_torus hE ht] at hb
  norm_num at hb

include h hE in
theorem firstBettiNumber_eq_two_iff :
    firstBettiNumber Y = 2 ↔ ¬IsComplexTorus E Y := by
  refine ⟨fun hb ht ↦ ?_, h.firstBettiNumber_of_not_torus hE⟩
  rw [ht.firstBettiNumber_surface hE] at hb
  norm_num at hb

include h hE in
theorem firstBettiNumber_eq_four_iff_order :
    firstBettiNumber Y = 4 ↔ canonicalOrder E Y = 1 :=
  (h.firstBettiNumber_eq_four_iff hE).trans (h.isComplexTorus_iff hE)

end HasTorusCover

end ComplexGeometry
