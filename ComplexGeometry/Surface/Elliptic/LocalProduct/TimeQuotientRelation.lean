module

public import ComplexGeometry.Torus.TranslationProjection

/-!
# Fiber relation and image of the orbit map after a change of time
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {X B C : Type*} {p : X → B} {P : ℂ × B → X} {q : B → C} {U : Set B} {a : B → ℂ}
  (L : Submodule ℤ ℂ) (hi : Injective q)
  (hπ : ∀ t, ∀ b ∈ U, p (P (t,b)) = b)

include hi hπ

theorem image_orbitCoordinate
    (hs : ∀ b ∈ U, ∀ x, p x = b → ∃ t, P (t,b) = x) :
    P '' (univ ×ˢ U) = (q ∘ p) ⁻¹' (q '' U) := by
  ext x
  constructor
  · rintro ⟨⟨t,b⟩,⟨-,hb⟩,rfl⟩
    exact ⟨b,hb,congrArg q (hπ t b hb).symm⟩
  · rintro ⟨b,hb,hx⟩
    obtain ⟨t,ht⟩ := hs b hb x (hi hx.symm)
    exact ⟨(t,b),⟨mem_univ _,hb⟩,ht⟩

theorem orbitCoordinate_eq_iff
    (he : ∀ b ∈ U, ∀ s t, P (s,b) = P (t,b) ↔ (a b)⁻¹ * (s - t) ∈ L)
    (x : ℂ × B) (hx : x ∈ univ ×ˢ U) (y : ℂ × B) (hy : y ∈ univ ×ˢ U) :
    P x = P y ↔ (q x.2,translationProjection L ((a x.2)⁻¹ * x.1)) =
      (q y.2,translationProjection L ((a y.2)⁻¹ * y.1)) := by
  obtain ⟨s,b⟩ := x
  obtain ⟨t,c⟩ := y
  by_cases h : b = c
  · subst c
    simpa only [Prod.mk.injEq, true_and, translationProjection_eq_iff,mul_sub] using he b hx.2 s t
  · constructor
    · exact fun h' ↦ (h ((hπ _ _ hx.2).symm.trans ((congrArg p h').trans (hπ _ _ hy.2)))).elim
    · exact fun h' ↦ (h (hi (congrArg Prod.fst h'))).elim

end ComplexGeometry
