module

import ComplexGeometry.Surface.Kodaira.Lines
public import ComplexGeometry.Surface.Intersection.Curve.EmbeddedElliptic
public import ComplexGeometry.Algebra.Affine.FiberMap
public import ComplexGeometry.Surface.Kodaira.Presentation
public import ComplexGeometry.Surface.Kodaira.Tower
import ComplexGeometry.Algebra.Affine.FiberEquiv
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Surface.Kodaira.Group.PlaneDeck
import ComplexGeometry.Surface.Kodaira.Map.MapTower
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryAffine

/-!
# Images of holomorphic maps between surfaces with primary Kodaira covers
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.IsPrimaryKodairaCover

variable {E F X Y U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace U] [ChartedSpace E U] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [T2Space Y] [TopologicalSpace V] [ChartedSpace F V]
  {d e : KodairaData} {p : ℂ × ℂ → U} {q : ℂ × ℂ → V} {σ : U → X} {π : V → Y}
  (hs : IsPrimaryKodairaCover E σ) (ht : IsPrimaryKodairaCover F π)
  (hp : d.IsPresentation E p) (hq : e.IsPresentation F q)

include ht hq in
theorem line_isEmbeddedEllipticCurve (b : ℂ) :
    IsEmbeddedEllipticCurve F (range (fun w : ℂ ↦ π (q (b, w)))) := by
  obtain ⟨hL, hf⟩ := ht.line_lattice hq b
  exact isEmbeddedEllipticCurve_of_line (P := π ∘ q)
    (fun z ↦ (hq.localDiffeomorph z).comp _ _ (ht.localDiffeomorph _)) b _
    (ht.line_eq_iff hq b)

include hs ht hp hq in
theorem image_of_affine_lift {f : X → Y} {A : AffineFiberMap}
    (hr : A.r * d.c = e.c * star A.a * A.a)
    (he : (π ∘ q) ∘ A.apply = f ∘ σ ∘ p) :
    (Surjective f ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) ∨
    (¬Surjective f ∧ ((∃ y : Y, ∀ x, f x = y) ∨ IsEmbeddedEllipticCurve F (range f))) := by
  have := hs.primary.1.manifold
  have := hs.primary.1.hausdorff
  have := ht.primary.1.manifold
  have := ht.primary.1.hausdorff
  have hP := hs.surjective.comp hp.surjective
  have hQ := ht.surjective.comp hq.surjective
  by_cases ha : A.a = 0
  · have hd := (hp.primary_iff hs.primary.1.dimension).mp hs.primary
    have hv := A.r_eq_zero hr hd ha
    have hj (x : ℂ × ℂ) : f (σ (p x)) = π (q (A.b, A.s * x.1 + A.t)) := by
      simpa only [comp_apply, AffineFiberMap.apply, ha, hv, zero_mul, zero_add]
        using (congrFun he x).symm
    refine .inr ⟨fun hf ↦ ht.not_surjective_vertical hq A.b (fun y ↦ ?_), ?_⟩
    · obtain ⟨x, hx⟩ := (hf.comp hP) y
      exact ⟨_, (hj x).symm.trans hx⟩
    by_cases h₀ : A.s = 0
    · refine .inl ⟨π (q (A.b, A.t)), fun x ↦ ?_⟩
      obtain ⟨z, rfl⟩ := hP x
      simpa only [h₀, zero_mul, zero_add, comp_apply] using hj z
    right
    have him : range f = range (fun w : ℂ ↦ π (q (A.b, w))) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨z, rfl⟩ := hP x
        exact ⟨_, (hj z).symm⟩
      rintro ⟨w, rfl⟩
      refine ⟨σ (p ((w - A.t) / A.s, 0)), ?_⟩
      simpa only [mul_div_cancel₀ _ h₀, sub_add_cancel] using hj ((w - A.t) / A.s, 0)
    rw [him]
    exact ht.line_isEmbeddedEllipticCurve hq A.b
  have hd := (hq.primary_iff ht.primary.1.dimension).mp ht.primary
  let D := A.equiv ha (A.r_ne_zero hr hd ha)
  left
  constructor
  · intro y
    obtain ⟨z, hz⟩ := (hQ.comp D.surjective) y
    exact ⟨_, (congrFun he z).symm.trans hz⟩
  apply isLocalDiffeomorph_of_surjective_chart hs.localDiffeomorph hs.surjective
  apply isLocalDiffeomorph_of_surjective_chart hp.localDiffeomorph hp.surjective
  rw [comp_assoc, ← he]
  exact fun z ↦ (D.isLocalDiffeomorph z).comp _ _
    ((hq.localDiffeomorph _).comp _ _ (ht.localDiffeomorph _))

include hs ht in
theorem image_cases {f : X → Y} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) :
    (Surjective f ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) ∨
    (¬Surjective f ∧ ((∃ y : Y, ∀ x, f x = y) ∨ IsEmbeddedEllipticCurve F (range f))) := by
  obtain ⟨d, p, _, h₁⟩ := hs.primary.exists_affine_presentation
  obtain ⟨e, q, _, h₂⟩ := ht.primary.exists_affine_presentation
  obtain ⟨A, hr, he⟩ := (hs.holomorphic_iff ht h₁ h₂).mp hf
  exact hs.image_of_affine_lift ht h₁ h₂ hr he

end ComplexGeometry.IsPrimaryKodairaCover
