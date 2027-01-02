module

import ComplexGeometry.Surface.Bielliptic.Presentation.ProductCover
import ComplexGeometry.Torus.Model
import ComplexGeometry.Surface.Bielliptic.Group.Fiber
import ComplexGeometry.Surface.Bielliptic.Group.Realization
import ComplexGeometry.Analysis.Jacobian.ConjugateJacobian
import ComplexGeometry.Manifold.Canonical.Descent.JacobianOrder
public import ComplexGeometry.Surface.Bielliptic.Group.Type
public import ComplexGeometry.Surface.Bielliptic.Presentation.Quotient
import ComplexGeometry.Surface.Classification.CoverClasses
import ComplexGeometry.Surface.EllipticBundle.Order

/-!
# Bi-elliptic surfaces as quotients of products

The translation orders on the first elliptic curve give the deck group
of this product cover. Both directions use the local bundle definition of
a bi-elliptic surface. No product decomposition of the canonical cover is
assumed.
-/

public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y] [T2Space Y]
  {n m : ℕ}

namespace BiellipticData

theorem admissible (d : BiellipticData n m) : BiellipticType n m := by
  obtain ⟨Z, _, _, _, _, hz, _, h, _⟩ := d.exists_quotient
  apply d.type_of_rotation
  rw [← h]
  exact hz.canonicalOrder_cases

variable {d : BiellipticData n m} {π : d.Product → Y}

namespace IsPresentation

theorem classify (h : d.IsPresentation E π) (hE : finrank ℂ E = 2) :
    IsBiellipticSurface E Y ∧ canonicalOrder E Y = n := by
  obtain ⟨e⟩ : Nonempty (E ≃ₗ[ℂ] ℂ × ℂ) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [finrank_prod, hE])
  let j := e.toContinuousLinearEquiv
  have ht := HasTorusCover.of_translation_cover j d.lattice h.localDiffeomorph h.surjective
  have := ht.compactSpace
  have := ht.connectedSpace
  let p := π ∘ d.project ∘ j
  have hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p :=
    fun x ↦ (j.toDiffeomorph.isLocalDiffeomorph x).comp _ _
      ((isLocalDiffeomorph_translationProjection d.lattice _).comp _ _ (h.localDiffeomorph _))
  have hs : Surjective p := h.surjective.comp
    ((show Surjective d.project from Quotient.mk_surjective).comp j.surjective)
  let G := ℕ × ℕ × d.lattice
  let A (g : G) (x : E) := j.symm (d.transform g.1 g.2.1 (j x) - g.2.2.val)
  have ha (g : G) : ContDiff ℂ ∞ (A g) := by unfold A transform; fun_prop
  have hj (g : G) (x : E) : jacobian (A g) x = d.c ^ g.1 := by
    have hd := ((ha g).differentiable (by simp)) x
    rw [← one_mul (d.c ^ g.1)]
    apply jacobian_triangular_coordinates j hd
      (b := g.1 • d.b + g.2.1 • d.u - g.2.2.val.1)
      (g := fun _ ↦ g.2.1 • d.v - g.2.2.val.2)
    intro z
    simp only [A, j.apply_symm_apply, transform]
    ext <;> simp <;> ring
  have hpa (g : G) : p ∘ A g = p := by
    funext x
    symm
    apply (h.orbits (j x) (j (A g x))).mpr
    refine ⟨g.1, g.2.1, ?_⟩
    simpa only [A, j.apply_symm_apply, sub_sub_cancel] using g.2.2.property
  have hg (x y : E) (he : p x = p y) : ∃ g, A g x = y := by
    obtain ⟨k, l, hl⟩ := (h.orbits (j x) (j y)).mp he
    exact ⟨(k, l, ⟨_, hl⟩), by simp [A]⟩
  have ho : canonicalOrder E Y = n := by
    refine canonicalOrder_eq_of_jacobian_powers hp hs A ha hpa hg
      (Nat.zero_lt_of_lt d.nontrivial) ?_ ⟨(1, 0, 0), 0, ?_⟩
    · intro g x
      rw [hj, ← pow_mul, Nat.mul_comm, pow_mul, d.primitive.pow_eq_one, one_pow]
    · rw [hj, pow_one]
      exact d.primitive
  exact ⟨(ht.isBiellipticSurface_iff_order hE).mpr (ho.trans_ne (ne_of_gt d.nontrivial)), ho⟩

end IsPresentation

end BiellipticData

/-- An arbitrary Hausdorff complex surface is bi-elliptic exactly when it
has the specified product presentation. -/
theorem isBiellipticSurface_iff_product (hE : finrank ℂ E = 2) :
    IsBiellipticSurface E Y ↔
      ∃ (n m : ℕ) (d : BiellipticData n m) (π : d.Product → Y), d.IsPresentation E π := by
  constructor
  · intro h
    obtain ⟨m, d, π, _, hp, _⟩ := h.exists_product_cover
    exact ⟨_, m, d, π, hp⟩
  · rintro ⟨n, m, d, π, hp⟩
    exact (hp.classify hE).1

/-- Existence, including the exact degree and the deck group of the
product cover as well as the order of the canonical bundle. -/
theorem exists_bielliptic_product_iff (n m : ℕ) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
      (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y) (d : BiellipticData n m) (π : d.Product → Y),
      IsBiellipticSurface (ℂ × ℂ) Y ∧ d.IsPresentation (ℂ × ℂ) π ∧
      canonicalOrder (ℂ × ℂ) Y = n ∧ IsCoveringMap π ∧
      (∀ y, Nat.card {x // π x = y} = n * m) ∧
      Nonempty (Multiplicative (ZMod n × ZMod m) ≃* deck π)) ↔ BiellipticType n m := by
  constructor
  · rintro ⟨_, _, _, _, d, _⟩
    exact d.admissible
  · intro h
    obtain ⟨d⟩ := h.nonempty
    obtain ⟨Y, t, c, mY, π, hp⟩ := d.exists_quotient
    exact ⟨Y, t, c, mY, d, π, hp⟩

end ComplexGeometry
