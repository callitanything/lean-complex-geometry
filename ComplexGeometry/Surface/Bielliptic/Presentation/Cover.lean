module

import ComplexGeometry.Algebra.GroupExtension.Central.SplitLattices
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Manifold.Canonical.Cover.Components
import ComplexGeometry.Manifold.Canonical.Cover.Monodromy
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Surface.EllipticBundle.Betti
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.EllipticBundle.Tower
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryDescent

/-!
# Finite covers of a bi-elliptic surface

The covering alternatives follow directly from the bundle definition.
The connected canonical cover has a free abelian fundamental group of
rank four. No initial covering by a torus is required.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  {π : X → Y}

theorem HasEllipticBundle.fundamentalGroup_of_four [T2Space Y] (h : HasEllipticBundle E Y)
    (hb : firstBettiNumber Y = 4) (y : Y) :
    Nonempty (FundamentalGroup Y y ≃* Multiplicative (Fin 4 → ℤ)) := by
  obtain ⟨B, F, _, _, _, _, f, hf⟩ := h
  obtain ⟨t⟩ := hf.nonempty_ellipticCoordinates
  obtain ⟨e⟩ := t.fundamentalGroup y
  have hχ : t.linearCharacter = 1 := by
    by_contra hχ
    rw [t.firstBettiNumber_of_nontrivial hχ] at hb
    norm_num at hb
  have hd : commutator (deck t.proj) = ⊥ := by
    by_contra hn
    rw [t.firstBettiNumber_eq_three_iff.mpr ⟨hχ, hn⟩] at hb
    norm_num at hb
  obtain ⟨a⟩ := equiv_four_of_commutative_lattice_extension t.vertical t.vertical_injective
    t.displacement t.displacement_surjective t.ker_displacement ((commutator_eq_bot_iff _).mp hd)
  exact ⟨e.trans a⟩

namespace IsBiellipticSurface

theorem of_compact_localDiffeomorph [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [IsManifold 𝓘(ℂ, E) ∞ X] (h : IsBiellipticSurface E Y)
    (hπ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π) :
    IsBiellipticSurface E X ∨ (HasEllipticBundle E X ∧ firstBettiNumber X = 4 ∧
      canonicalOrder E X = 1) := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.manifold
  have he := h.2.2.of_compact_localDiffeomorph h.1.dimension hπ
  have hx : IsCompactComplexSurface E X :=
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, h.1.dimension⟩
  rcases he.firstBettiNumber_cases with hb|hb|hb
  · exact .inl ⟨hx, hb, he⟩
  · have hp : IsPrimaryKodairaCover E π :=
      ⟨⟨hx, hb, he⟩, hπ, surjective_of_compact_localDiffeomorph hπ⟩
    have hn : ¬IsPrimaryKodairaSurface E Y := by
      intro h'
      have hb' := h'.2.1
      rw [h.2.1] at hb'
      norm_num at hb'
    have hb' := hp.firstBettiNumber_of_not_primary hn
    rw [h.2.1] at hb'
    norm_num at hb'
  · refine .inr ⟨he, hb, ?_⟩
    by_contra hn
    rw [(he.firstBettiNumber_eq_two_iff_order h.1.dimension).mpr hn] at hb
    norm_num at hb

variable [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem canonicalRoot_four [FiniteDimensional ℂ E] (h : IsBiellipticSurface E Y)
    {n : ℕ} {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
    (hd : n = canonicalOrder E Y) :
    HasEllipticBundle E (CanonicalRoot s hn hs) ∧
      firstBettiNumber (CanonicalRoot s hn hs) = 4 := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.compact
  have : ConnectedSpace (CanonicalRoot s hn hs) := CanonicalRoot.connectedSpace_of_order hd
  rcases h.of_compact_localDiffeomorph (π := CanonicalRoot.base (s := s) (hn := hn) (hs := hs))
    CanonicalRoot.isLocalDiffeomorph_base with hb|⟨ht,hb,_⟩
  · have ho := hb.canonicalOrder_cases
    rw [CanonicalRoot.canonicalOrder_eq_one] at ho
    omega
  · exact ⟨ht, hb⟩

theorem exists_lattice_kernel (h : IsBiellipticSurface E Y) (y : Y) :
    ∃ χ : FundamentalGroup Y y →* rootsOfUnity (canonicalOrder E Y) ℂ,
      Surjective χ ∧ χ.ker.index = canonicalOrder E Y ∧
        Nonempty (χ.ker ≃* Multiplicative (Fin 4 → ℤ)) := by
  have := h.1.compact
  have := h.1.hausdorff
  have := h.1.connected
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [h.1.dimension]; decide)
  have h₁ := h.2.2.canonicalOrder_pos h.1.dimension
  obtain ⟨f, hf, h₀⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨f, hf⟩
  let R := CanonicalRoot s h₁ h₀
  let : ConnectedSpace R := CanonicalRoot.connectedSpace_of_order rfl
  obtain ⟨ht, hb⟩ := h.canonicalRoot_four (s := s) (hn := h₁) (hs := h₀) rfl
  obtain ⟨x, χ, _, hχ, hi, ⟨e⟩⟩ := CanonicalRoot.exists_monodromy
    (s := s) (hn := h₁) (hs := h₀) y
  exact ⟨χ, hχ, hi, ⟨e.trans (ht.fundamentalGroup_of_four hb x).some⟩⟩

end IsBiellipticSurface

end ComplexGeometry
