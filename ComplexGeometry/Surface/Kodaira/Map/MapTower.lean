module

public import ComplexGeometry.Surface.Kodaira.Tower
public import ComplexGeometry.Algebra.Affine.FiberMap
public import ComplexGeometry.Surface.Kodaira.Presentation
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
import ComplexGeometry.Manifold.Quotient.QuotientModels
import ComplexGeometry.Surface.Kodaira.Map.Lift
import ComplexGeometry.Topology.Covering.Deck.CoverTower
import ComplexGeometry.Topology.Covering.Homology.LiftPowers

/-!
# Affine lifts across arbitrary finite primary covers
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E F X Y U V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace U] [ChartedSpace E U] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [T2Space Y] [TopologicalSpace V] [ChartedSpace F V]
  {d e : KodairaData} {p : ℂ × ℂ → U} {q : ℂ × ℂ → V} {σ : U → X} {π : V → Y}

namespace IsPrimaryKodairaCover

variable (hs : IsPrimaryKodairaCover E σ) (ht : IsPrimaryKodairaCover F π)
  (hp : d.IsPresentation E p) (hq : e.IsPresentation F q)

include ht hq in
theorem plane_quotient : IsQuotientCoveringMap (π ∘ q) (deck (π ∘ q)) :=
  isQuotientCoveringMap_comp_deck hq.quotient.isCoveringMap ht.finiteCovering.1
    hq.surjective ht.surjective

include ht hq hp in
theorem affine_of_periods (hd : d.c ≠ 0) {u : ℂ × ℂ → ℂ × ℂ} (hu : Differentiable ℂ u)
    (he : ∀ x y, p x = p y → π (q (u x)) = π (q (u y))) :
    ∃ A : AffineFiberMap, u = A.apply ∧ A.r * d.c = e.c * star A.a * A.a := by
  obtain ⟨n, hn, hpow⟩ := exists_pow_lift_periods (G := d.Shift) (X := ℂ × ℂ)
    hq.quotient ht.finiteCovering.1 ht.surjective ht.finiteCovering.2
  have hr : d.RespectsPowers e n u := fun g ↦ hpow u hu.continuous g
    (fun x ↦ he _ _ (hp.proj_smul g x))
  exact hr.affine hd hn hu

include hs ht hp hq

theorem affine_lift {f : X → Y} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)
    {x y : ℂ × ℂ} (he : π (q y) = f (σ (p x))) :
    ∃ A : AffineFiberMap, A.r * d.c = e.c * star A.a * A.a ∧
      A.apply x = y ∧ (π ∘ q) ∘ A.apply = f ∘ σ ∘ p := by
  have := hs.primary.1.manifold
  have := hs.primary.1.hausdorff
  have hd := (hp.primary_iff hs.primary.1.dimension).mp hs.primary
  have hv : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, F) ∞ (π ∘ q) :=
    fun z ↦ (hq.localDiffeomorph z).comp _ _ (ht.localDiffeomorph _)
  obtain ⟨u, ⟨hu, hxy, hc⟩, _⟩ :=
    existsUnique_contMDiff_lift (ht.plane_quotient hq).isCoveringMap hv
      (hf.comp (hs.localDiffeomorph.contMDiff.comp hp.localDiffeomorph.contMDiff))
      (x := x) (y := y) he
  have hi (v w : ℂ × ℂ) (h : p v = p w) : π (q (u v)) = π (q (u w)) :=
    (congrFun hc v).trans ((congrArg (f ∘ σ) h).trans (congrFun hc w).symm)
  obtain ⟨A, rfl, hr⟩ := ht.affine_of_periods hp hq hd
    ((contMDiff_iff_contDiff.mp hu).differentiable (by simp)) hi
  exact ⟨A, hr, hxy, hc⟩

theorem holomorphic_iff {f : X → Y} :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f ↔
      ∃ A : AffineFiberMap, A.r * d.c = e.c * star A.a * A.a ∧
        (π ∘ q) ∘ A.apply = f ∘ σ ∘ p := by
  constructor
  · intro hf
    obtain ⟨y, hy⟩ := (ht.surjective.comp hq.surjective) (f (σ (p 0)))
    obtain ⟨A, hc, _, he⟩ := hs.affine_lift ht hp hq hf (x := 0) hy
    exact ⟨A, hc, he⟩
  rintro ⟨A, _, he⟩
  apply contMDiff_of_surjective_chart hs.localDiffeomorph hs.surjective
  apply contMDiff_of_surjective_chart hp.localDiffeomorph hp.surjective
  rw [comp_assoc, ← he]
  exact (ht.localDiffeomorph.contMDiff.comp hq.localDiffeomorph.contMDiff).comp A.contDiff.contMDiff

end IsPrimaryKodairaCover

end ComplexGeometry
