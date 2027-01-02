module

import ComplexGeometry.Surface.Inoue.Map.Lift
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
public import ComplexGeometry.Surface.Inoue.Basic
public import ComplexGeometry.Surface.Inoue.Upper.Family.Conjugacy
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Lifting and descending maps of Inoue surfaces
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

/-- A selected quotient presentation. Compactness is needed on the source
when forcing an arbitrary holomorphic lift to be affine. -/
structure InouePresentation (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    (H : Subgroup UpperAffine) (p : InouePlane → X) : Prop where
  group : IsInoueGroup H
  quotient : IsQuotientCoveringMap p H
  chart : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, E) ∞ p

theorem IsInoueSurface.exists_presentation (h : IsInoueSurface E X) :
    ∃ H p, InouePresentation E H p (X := X) := by
  obtain ⟨_, H, p, hH, hp, hd⟩ := h
  exact ⟨H, p, hH, hp, hd⟩

namespace InouePresentation

variable (hp : InouePresentation E H p) (hq : InouePresentation D K q)

include hp hq

theorem descend {A : UpperAffine} (ha : A.MapsGroup H K) :
    ∃! f : X → Y, q ∘ A.toDiffeomorph = f ∘ p := by
  obtain ⟨s, hs⟩ := hp.quotient.surjective.hasRightInverse
  let f := q ∘ A.toDiffeomorph ∘ s
  have he : q ∘ A.toDiffeomorph = f ∘ p := by
    funext x
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (hp.quotient.apply_eq_iff_mem_orbit.mp (hs (p x)))
    obtain ⟨k, hk⟩ := A.mapsGroup_iff.mp ha g
    change q (A • x) = q (A • s (p x))
    rw [← hg, hk, hq.quotient.map_smul]
  exact ⟨f, he, fun _ hl ↦ hp.quotient.surjective.injective_comp_right (hl.symm.trans he)⟩

theorem local_of_affine {A : UpperAffine} {f : X → Y}
    (he : q ∘ A.toDiffeomorph = f ∘ p) :
    Surjective f ∧ IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f := by
  constructor
  · have hs : Surjective (f ∘ p) := he ▸ hq.quotient.surjective.comp A.toDiffeomorph.surjective
    exact Surjective.of_comp hs
  apply isLocalDiffeomorph_of_surjective_chart hp.chart hp.quotient.surjective
  rw [← he]
  exact fun x ↦ (A.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hq.chart _)

variable [CompactSpace X]

theorem affine_lift {f : X → Y} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f)
    (hn : ¬ ∃ y, ∀ x, f x = y) {x y : InouePlane} (he : q y = f (p x)) :
    ∃ A : UpperAffine, A.MapsGroup H K ∧ A • x = y ∧ q ∘ A.toDiffeomorph = f ∘ p := by
  obtain ⟨F, ⟨hF, hxy, hcomm⟩, _⟩ := existsUnique_contMDiff_lift hq.quotient.isCoveringMap
    hq.chart (hf.comp hp.chart.contMDiff) (x := x) he
  have h := Intertwines.of_lift hp.quotient hq.quotient hF.continuous hcomm
  rcases h.cases hp.quotient hq.quotient hp.group hq.group hF with hc | ⟨A, ha, hA⟩
  · exfalso
    apply hn
    refine ⟨q (F base), fun z ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hp.quotient.surjective z
    exact (congrFun hcomm u).symm.trans (congrArg q (hc u))
  exact ⟨A, ha, (hA x).symm.trans hxy, funext fun z ↦ (congrArg q (hA z).symm).trans
    (congrFun hcomm z)⟩

theorem holomorphic_iff {f : X → Y} :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ f ↔
      (∃ y, ∀ x, f x = y) ∨ ∃ A : UpperAffine, A.MapsGroup H K ∧
        q ∘ A.toDiffeomorph = f ∘ p := by
  constructor
  · intro hf
    by_cases hn : ∃ y, ∀ x, f x = y
    · exact .inl hn
    obtain ⟨y, hy⟩ := hq.quotient.surjective (f (p base))
    obtain ⟨A, ha, _, hA⟩ := hp.affine_lift hq hf hn hy
    exact .inr ⟨A, ha, hA⟩
  rintro (⟨y, hy⟩ | ⟨A, _, he⟩)
  · rw [show f = fun _ ↦ y from funext hy]
    exact contMDiff_const
  exact (hp.local_of_affine hq he).2.contMDiff

end InouePresentation

end ComplexGeometry
