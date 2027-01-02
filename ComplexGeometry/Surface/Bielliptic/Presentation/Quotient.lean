module

public import ComplexGeometry.Surface.Bielliptic.Presentation.Product
import ComplexGeometry.Manifold.Quotient.FreePair
import ComplexGeometry.Manifold.Product.ProductCharts
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Manifold.Quotient.QuotientModels
import ComplexGeometry.Surface.Classification.CoverClasses
import ComplexGeometry.Torus.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The holomorphic quotient associated with bi-elliptic data
-/

@[expose] public noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry.BiellipticData

variable {n m : ℕ} (d : BiellipticData n m)

theorem exists_product_equiv :
    ∃ e : d.Product ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, ℂ).prod 𝓘(ℂ, ℂ)⟯
      (EllipticQuotient d.base × EllipticQuotient d.fiber),
      e ∘ d.project = Prod.map (translationProjection d.base) (translationProjection d.fiber) := by
  have hp := isLocalDiffeomorph_prod_domain (isLocalDiffeomorph_translationProjection d.base)
    (isLocalDiffeomorph_translationProjection d.fiber)
  have hs : Surjective (Prod.map (translationProjection d.base) (translationProjection d.fiber)) :=
    Surjective.prodMap Quotient.mk_surjective Quotient.mk_surjective
  refine exists_diffeomorph_of_same_fibers_models (isLocalDiffeomorph_translationProjection d.lattice)
    Quotient.mk_surjective hp hs ?_
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Prod.map_apply, Prod.mk.injEq, translationProjection_eq_iff,
    lattice, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub]

/-- The quotient map on the product torus, with its orbit relation on the plane. -/
structure IsPresentation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (π : d.Product → Y) : Prop where
  localDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ π
  surjective : Surjective π
  orbits : ∀ x y, π (d.project x) = π (d.project y) ↔ d.Related x y

theorem exists_quotient :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
      (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y) (π : d.Product → Y),
      IsBiellipticSurface (ℂ × ℂ) Y ∧ d.IsPresentation (ℂ × ℂ) π ∧
      canonicalOrder (ℂ × ℂ) Y = n ∧ IsCoveringMap π ∧
      (∀ y, Nat.card {x // π x = y} = n * m) ∧
      Nonempty (Multiplicative (ZMod n × ZMod m) ≃* deck π) := by
  have := compactSpace_complexTorus d.lattice
  obtain ⟨Y, tY, cY, mY, π, hY, _, _, hs, hp, hd, he, hf, hg, hk⟩ :=
    exists_free_pair_quotient d.rotation_holomorphic d.translation_holomorphic
      d.commute (Nat.zero_lt_of_lt d.nontrivial) d.positive d.free
  have ho : canonicalOrder (ℂ × ℂ) Y = n :=
    (hk 1 d.volume.1 (fun _ ↦ one_ne_zero) d.c d.volume.2.1 d.volume.2.2).trans
      d.primitive.eq_orderOf.symm
  have ht : HasTorusCover (ℂ × ℂ) Y := ⟨d.lattice, inferInstance, inferInstance, π, hd, hs⟩
  have hb := (ht.isBiellipticSurface_iff_order (by simp [finrank_prod])).mpr
    (ho.trans_ne (ne_of_gt d.nontrivial))
  exact ⟨Y, tY, cY, mY, π, hb, ⟨hd, hs, fun x y ↦ (he _ _).trans (d.related_iff x y).symm⟩,
    ho, hp, hf, hg⟩

end ComplexGeometry.BiellipticData
