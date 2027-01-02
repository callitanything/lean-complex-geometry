module

import ComplexGeometry.Manifold.Product.ProductCharts
import ComplexGeometry.Manifold.Quotient.PartialQuotient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Holomorphic fiber bundles from a presentation by local diffeomorphisms

A trivialization is a biholomorphism over an entire open subset of the base.
For a presentation on a product of vector spaces it suffices to compare the
two fiber relations after restricting the first coordinate to a small open set.
-/

@[expose] public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable (E D W F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace F] [ChartedSpace W F]
  {Y B : Type*} [TopologicalSpace Y] [ChartedSpace E Y]
  [TopologicalSpace B] [ChartedSpace D B]

/-- A holomorphically locally trivial bundle over a complex manifold with
typical fiber F. The first component of every trivialization is the projection. -/
def IsHolomorphicFiberBundle (f : Y → B) : Prop :=
  ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f ∧ Surjective f ∧
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
    ∃ e : PartialDiffeomorph 𝓘(ℂ, E) (𝓘(ℂ, D).prod 𝓘(ℂ, W)) Y (B × F) ∞,
      e.source = f ⁻¹' U ∧ e.target = U ×ˢ univ ∧ ∀ y ∈ e.source, (e y).1 = f y

variable {E D W F} {P : D × W → Y} {q : D → B} {r : W → F}

/-- The set of points above one coordinate in a product presentation. -/
def sliceImage (P : D × W → Y) (u : D) : Set Y := range (fun w ↦ P (u, w))

theorem exists_holomorphicFiberBundle_of_product
    (hP : IsLocalDiffeomorph 𝓘(ℂ, D × W) 𝓘(ℂ, E) ∞ P) (hs : Surjective P)
    (hq : IsLocalDiffeomorph 𝓘(ℂ, D) 𝓘(ℂ, D) ∞ q) (ht : Surjective q)
    (hr : IsLocalDiffeomorph 𝓘(ℂ, W) 𝓘(ℂ, W) ∞ r) (hv : Surjective r)
    (hh : ∀ x y, P x = P y → q x.1 = q y.1)
    (hi : ∀ u v, q u = q v → sliceImage P u = sliceImage P v)
    (hk : ∀ u z w, P (u, z) = P (u, w) ↔ r z = r w) :
    ∃ f : Y → B, IsHolomorphicFiberBundle E D W F f ∧ ∀ x, f (P x) = q x.1 := by
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let f := fun y ↦ q (s y).1
  have he (x : D × W) : f (P x) = q x.1 := hh _ _ (hs' (P x))
  refine ⟨f, ⟨?_, ?_, ?_⟩, he⟩
  · have hcomp : ContMDiff 𝓘(ℂ, D × W) 𝓘(ℂ, D) ∞ (f ∘ P) := by
      rw [show f ∘ P = q ∘ Prod.fst from funext he]
      exact hq.contMDiff.comp contDiff_fst.contMDiff
    have h := contMDiffOn_of_comp_chart hP isOpen_univ hcomp.contMDiffOn
    rwa [image_univ, hs.range_eq, contMDiffOn_univ] at h
  · intro b
    obtain ⟨u, rfl⟩ := ht b
    exact ⟨P (u, 0), he _⟩
  · intro b
    obtain ⟨u, rfl⟩ := ht b
    obtain ⟨V, hV, hu, hinj⟩ := hq.isLocalHomeomorph.isLocallyInjective u
    let S := V ×ˢ (univ : Set W)
    have hS : IsOpen S := hV.prod isOpen_univ
    have hne : S.Nonempty := ⟨(u, 0), hu, mem_univ _⟩
    have hrel : ∀ x ∈ S, ∀ y ∈ S, P x = P y ↔ Prod.map q r x = Prod.map q r y := by
      rintro ⟨v, z⟩ ⟨hv₁, _⟩ ⟨w, t⟩ ⟨hw₁, _⟩
      constructor
      · intro h
        have hvw : v = w := hinj hv₁ hw₁ (hh _ _ h)
        subst w
        exact Prod.ext rfl ((hk _ _ _).mp h)
      · intro h
        have hvw : v = w := hinj hv₁ hw₁ (congrArg Prod.fst h)
        subst w
        exact (hk _ _ _).mpr (congrArg Prod.snd h)
    obtain ⟨e, h₁, h₂, h₃⟩ := exists_partialDiffeomorph_of_same_fibers hP
      (isLocalDiffeomorph_prod_domain hq hr) hS hne hrel
    refine ⟨q '' V, hq.isOpenMap V hV, mem_image_of_mem q hu, e, ?_, ?_, ?_⟩
    · rw [h₁]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.1, hx.1, (he x).symm⟩
      · rintro ⟨v, hv₁, hv₂⟩
        obtain ⟨⟨w, z⟩, rfl⟩ := hs y
        have hslice : P (w, z) ∈ sliceImage P v := by
          rw [hi v w (hv₂.trans (he (w, z)))]
          exact ⟨z, rfl⟩
        obtain ⟨t, ht⟩ := hslice
        exact ⟨(v, t), ⟨hv₁, mem_univ _⟩, ht⟩
    · rw [h₂]
      simp only [S, prodMap_image_prod, image_univ, hv.range_eq]
    · rw [h₁]
      rintro _ ⟨x, hx, rfl⟩
      rw [h₃ x hx, he]
      rfl

end ComplexGeometry
