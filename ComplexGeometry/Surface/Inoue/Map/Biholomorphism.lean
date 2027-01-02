module

import ComplexGeometry.Surface.Inoue.Map.Degree
public import ComplexGeometry.Surface.Inoue.Map.Maps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Finite unramified maps and the biholomorphism criterion for Inoue surfaces
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

open InouePlane

variable {X Y E D : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D]
  [ChartedSpace E X] [ChartedSpace D Y] {H K : Subgroup UpperAffine}
  {p : InouePlane → X} {q : InouePlane → Y}

namespace InouePresentation

theorem nontrivial (hp : InouePresentation E H p) : Nontrivial X := by
  let z : InouePlane := ⟨(Complex.I, 1), show 0 < Complex.I.im by simp⟩
  by_contra! hs
  have he := hp.quotient.isCoveringMap.const_of_comp continuous_id
    (fun _ _ ↦ Subsingleton.elim _ _) base z
  exact zero_ne_one (α := ℂ) (congrArg (fun a : InouePlane ↦ a.val.2) he)

variable (hp : InouePresentation E H p) (hq : InouePresentation D K q)
include hp hq

private theorem nonconstant_of_affine {A : UpperAffine} {f : X → Y}
    (he : q ∘ A.toDiffeomorph = f ∘ p) : ¬ ∃ y, ∀ x, f x = y := by
  have := hq.nontrivial
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  have hs := (hp.local_of_affine hq he).1
  obtain ⟨x, rfl⟩ := hs a
  obtain ⟨w, rfl⟩ := hs b
  rintro ⟨y, hy⟩
  exact hab ((hy x).trans (hy w).symm)

variable [CompactSpace X]

theorem exists_nonconstant_iff :
    (∃ f : X → Y, ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f ∧ ¬ ∃ y, ∀ x, f x = y) ↔
      ∃ A : UpperAffine, A.MapsGroup H K := by
  constructor
  · rintro ⟨f, hf, hn⟩
    obtain ⟨A, ha, _⟩ := ((hp.holomorphic_iff hq).mp hf).resolve_left hn
    exact ⟨A, ha⟩
  rintro ⟨A, ha⟩
  obtain ⟨f, he, _⟩ := hp.descend hq ha
  exact ⟨f, (hp.local_of_affine hq he).2.contMDiff, hp.nonconstant_of_affine hq he⟩

theorem lift_biholomorphism (e : X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, D)⟯ Y) :
    ∃ A : UpperAffine, A.MapsGroup H K ∧ (A⁻¹).MapsGroup K H ∧
      q ∘ A.toDiffeomorph = e ∘ p := by
  have := hp.nontrivial
  have hn : ¬ ∃ y, ∀ x, e x = y := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    rintro ⟨y, hy⟩
    exact hab (e.injective ((hy a).trans (hy b).symm))
  obtain ⟨A, ha, he⟩ := ((hp.holomorphic_iff hq).mp e.contMDiff).resolve_left hn
  refine ⟨A, ha, ha.index_eq_one_iff.mp ?_, he⟩
  rw [← hp.card_fiber hq ha he (e (p base)), Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y ↦ Subtype.ext (e.injective (x.property.trans y.property.symm))⟩,
    ⟨p base, rfl⟩⟩

theorem biholomorphic_iff :
    Nonempty (X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, D)⟯ Y) ↔
      ∃ A : UpperAffine, A.MapsGroup H K ∧ (A⁻¹).MapsGroup K H := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨A, ha, hi, _⟩ := hp.lift_biholomorphism hq e
    exact ⟨A, ha, hi⟩
  rintro ⟨A, ha, hi⟩
  obtain ⟨e, _⟩ := hp.exists_biholomorphism hq ha hi
  exact ⟨e⟩

end InouePresentation

theorem IsInoueSurface.finiteCovering_of_nonconstant
    (hx : IsInoueSurface E X) (hy : IsInoueSurface D Y) {f : X → Y}
    (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f) (hn : ¬ ∃ y, ∀ x, f x = y) :
    Surjective f ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f ∧ IsCoveringMap f ∧
      ∀ y, Finite {x // f x = y} := by
  have := hx.surface.compact
  have := hx.surface.hausdorff
  have := hy.surface.hausdorff
  obtain ⟨H, p, hp⟩ := hx.exists_presentation
  obtain ⟨K, q, hq⟩ := hy.exists_presentation
  obtain ⟨A, _, he⟩ := ((hp.holomorphic_iff hq).mp hf).resolve_left hn
  obtain ⟨hs, hd⟩ := hp.local_of_affine hq he
  have hc := isLocalHomeomorph_iff_isCoveringMap.mp hd.isLocalHomeomorph
  refine ⟨hs, hd, hc, fun y ↦ ?_⟩
  have hk : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage hf.continuous).isCompact
  exact (hk.finite ⟨(hc y).1⟩).to_subtype

end ComplexGeometry
