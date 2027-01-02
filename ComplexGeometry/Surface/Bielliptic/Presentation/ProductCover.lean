module

public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
import ComplexGeometry.Surface.Bielliptic.Presentation.Periods
import ComplexGeometry.Topology.Covering.Quotient.TransportCover
public import ComplexGeometry.Surface.Bielliptic.Group.Type
import ComplexGeometry.Manifold.Canonical.Cover.CyclicCover
import ComplexGeometry.Manifold.Canonical.Cover.Monodromy
import ComplexGeometry.Manifold.Canonical.Descent.CyclicQuotient
import ComplexGeometry.Manifold.Quotient.QuotientModels
import ComplexGeometry.Surface.Bielliptic.Presentation.Torus
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.Coordinates
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The product cover of an arbitrary bi-elliptic surface
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] {n m : ℕ}

namespace BiellipticData

variable (d : BiellipticData n m)

theorem presentation_of_plane {p : ℂ × ℂ → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p) (hs : Surjective p)
    (he : ∀ x y, p x = p y ↔ d.Related x y) :
    ∃ π : d.Product → Y, d.IsPresentation E π ∧ π ∘ d.project = p := by
  obtain ⟨Z, _, _, _, q, _, hq, _⟩ := d.exists_quotient
  have hd : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (q ∘ d.project) :=
    fun x ↦ (isLocalDiffeomorph_translationProjection d.lattice x).comp _ _ (hq.localDiffeomorph _)
  obtain ⟨e, hf⟩ := exists_diffeomorph_of_same_fibers_models hd
    (hq.surjective.comp Quotient.mk_surjective) hp hs
    (fun x y ↦ (hq.orbits x y).trans (he x y).symm)
  refine ⟨e ∘ q, ⟨fun x ↦ (hq.localDiffeomorph x).comp _ _ (e.isLocalDiffeomorph _),
    e.surjective.comp hq.surjective, ?_⟩, hf⟩
  intro x y
  exact e.injective.eq_iff.trans (hq.orbits x y)

namespace IsPresentation

variable {d} {π : d.Product → Y} (h : d.IsPresentation E π)

include h in
theorem cover :
    IsCoveringMap π ∧ (∀ y, Nat.card {x // π x = y} = n * m) ∧
      Nonempty (Multiplicative (ZMod n × ZMod m) ≃* deck π) := by
  obtain ⟨Z, _, _, _, q, _, hq, _, hc, hf, ⟨hg⟩⟩ := d.exists_quotient
  have he (x y : d.Product) : q x = q y ↔ π x = π y := by
    obtain ⟨a, rfl⟩ := (show Surjective d.project from Quotient.mk_surjective) x
    obtain ⟨b, rfl⟩ := (show Surjective d.project from Quotient.mk_surjective) y
    exact (hq.orbits a b).trans (h.orbits a b).symm
  obtain ⟨e, rfl⟩ := exists_diffeomorph_of_same_fibers_models hq.localDiffeomorph hq.surjective
    h.localDiffeomorph h.surjective he
  exact transport_cover hc hf ⟨hg⟩ e.toHomeomorph

end IsPresentation

/-- The intermediate cyclic cover coming from the extra translations alone. -/
theorem exists_shift_cover {p : ℂ × ℂ → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p) (hs : Surjective p)
    (he : ∀ x y, p x = p y ↔ ∃ l : ℕ, d.shift^[l] x - y ∈ d.lattice) :
    ∃ π : d.Product → Y, IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π ∧ Surjective π ∧
      π ∘ d.project = p ∧ IsCoveringMap π ∧ (∀ y, Nat.card {x // π x = y} = m) ∧
      Nonempty (Multiplicative (ZMod m) ≃* deck π) := by
  have := compactSpace_complexTorus d.lattice
  have hper (l : ℕ) (x : d.Product) : d.translation^[l] x = x ↔ m ∣ l := by
    simpa only [iterate_zero_apply, dvd_zero, true_and] using d.free 0 l x
  obtain ⟨Z, _, _, _, q, _, _, _, ht, hc, hd, hg, hf, hk, _⟩ :=
    exists_free_cyclic_quotient d.translation_holomorphic d.positive hper
  have hq : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ (q ∘ d.project) :=
    fun x ↦ (isLocalDiffeomorph_translationProjection d.lattice x).comp _ _ (hd _)
  have heq (x y : ℂ × ℂ) : (q ∘ d.project) x = (q ∘ d.project) y ↔ p x = p y := by
    simp only [comp_apply, hg, translation, project, translationQuotientMap_iterate,
      translationProjection_eq_iff, he]
  obtain ⟨e, hπ⟩ := exists_diffeomorph_of_same_fibers_models hq
    (ht.comp Quotient.mk_surjective) hp hs heq
  exact ⟨e ∘ q, fun x ↦ (hd x).comp _ _ (e.isLocalDiffeomorph _), e.surjective.comp ht,
    hπ, transport_cover hc hf hk e.toHomeomorph⟩

end BiellipticData

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y]

open CanonicalRoot in
theorem IsBiellipticSurface.canonicalRoot_product (h : IsBiellipticSurface E Y)
    {s : canonicalPower E Y n} {hn : 0 < n} {hs : ∀ y, s.val y ≠ 0}
    (hd : n = canonicalOrder E Y) :
    ∃ (m : ℕ) (d : BiellipticData n m) (q : d.Product → CanonicalRoot s hn hs),
      BiellipticType n m ∧ d.IsPresentation E (base ∘ q) ∧
      IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ q ∧ Surjective q ∧ IsCoveringMap q ∧
      (∀ y, Nat.card {x // q x = y} = m) ∧ Nonempty (Multiplicative (ZMod m) ≃* deck q) := by
  have := h.1.hausdorff
  have ht := h.canonicalRoot_isComplexTorus (s := s) (hn := hn) (hs := hs) hd
  have hn' := h.canonicalOrder_cases
  rw [← hd] at hn'
  have h₁ : 1 < n := by omega
  let : NeZero n := ⟨hn.ne'⟩
  let ζ := (Complex.isPrimitiveRoot_exp n hn.ne').toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.val : ℂ) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hfix (x : CanonicalRoot s hn hs) : ζ • x ≠ x := by
    intro he
    have hg : ζ = 1 := smul_injective x (he.trans (one_smul _ _).symm)
    exact hζ.ne_one h₁ (by rw [hg]; rfl)
  obtain ⟨L, _, _, π, b, hp, hp', hπ, ha⟩ := ht.exists_diagonal_coordinates h.1.dimension
    (isLocalDiffeomorph_smul ζ) hfix volume.property value_ne_zero
    (powerPullback_volume_smul ζ) (hζ.ne_one h₁)
  obtain ⟨m, d, ht', _, _, he, hg⟩ := DiagonalAction.exists_bielliptic_data
    hπ ha hζ isQuotientCoveringMap_base hn'
  obtain ⟨q, hq, hq', hf, hc⟩ := d.exists_shift_cover hp hp' he
  refine ⟨m, d, q, ht', ⟨fun x ↦ (hq x).comp _ _ (isLocalDiffeomorph_base _),
    surjective_base.comp hq', ?_⟩, hq, hq', hc⟩
  intro x y
  change base ((q ∘ d.project) x) = base ((q ∘ d.project) y) ↔ _
  rw [hf]
  exact hg x y

theorem IsBiellipticSurface.exists_product_cover (h : IsBiellipticSurface E Y) :
    ∃ (m : ℕ) (d : BiellipticData (canonicalOrder E Y) m) (π : d.Product → Y),
      BiellipticType (canonicalOrder E Y) m ∧ d.IsPresentation E π ∧ IsCoveringMap π ∧
      (∀ y, Nat.card {x // π x = y} = canonicalOrder E Y * m) ∧
      Nonempty (Multiplicative (ZMod (canonicalOrder E Y) × ZMod m) ≃* deck π) := by
  have := h.1.hausdorff
  have := h.1.compact
  have := h.1.connected
  have ho := h.2.2.canonicalOrder_pos h.1.dimension
  obtain ⟨g, hg, hs⟩ := mem_trivialDegrees_iff.mp
    ((mem_trivialDegrees_iff_order_dvd E Y (canonicalOrder E Y)).mpr (dvd_refl _))
  let s : canonicalPower E Y (canonicalOrder E Y) := ⟨g, hg⟩
  obtain ⟨m, d, q, ht, hq, _⟩ := h.canonicalRoot_product (s := s) (hs := hs) (hn := ho) rfl
  exact ⟨m, d, _, ht, hq, hq.cover⟩

end ComplexGeometry
