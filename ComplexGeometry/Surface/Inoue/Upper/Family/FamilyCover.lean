module

import ComplexGeometry.Topology.Map.LocalHomeomorphism.CoverPullback
public import ComplexGeometry.Surface.Inoue.Family.Pullback
import ComplexGeometry.Manifold.Product.ProductCharts
import ComplexGeometry.Surface.Inoue.Family.FamilyFiber

/-!
# Families covered by a product with the upper half-plane and the line
-/

@[expose] public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X]

/-- A covering over the base curve with the prescribed horizontal action
on each fiber. The subgroup on a fiber may depend on the base point. -/
structure IsUpperFamilyCover (C : ModelWithCorners ℂ E I)
    (π : X → B) (p : InouePlane × B → X) : Prop where
  onto : Surjective p
  covering : IsCoveringMap p
  chart : IsLocalDiffeomorph (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) C ∞ p
  over : ∀ z, π (p z) = z.2
  orbits : ∀ b, ∃ H : Subgroup UpperAffine, UpperAffine.Expanding H ∧
    ∀ x y, p (x, b) = p (y, b) ↔ ∃ g : H, g • x = y

namespace IsUpperFamilyCover

theorem product (C : ModelWithCorners ℂ E I) (B : Type*) [TopologicalSpace B]
    [ChartedSpace ℂ B] {H : Subgroup UpperAffine} {q : InouePlane → X}
    (h : UpperAffine.Expanding H) (hq : IsQuotientCoveringMap q H)
    (hd : IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) C ∞ q) :
    IsUpperFamilyCover (C.prod 𝓘(ℂ, ℂ)) (Prod.snd : X × B → B) (Prod.map q id) where
  onto := hq.surjective.prodMap surjective_id
  covering := ((isCoveringMap_id_prod (D := B) hq.isCoveringMap).comp_homeomorph
    (Homeomorph.prodComm InouePlane B)).homeomorph_comp (Homeomorph.prodComm B X)
  chart := isLocalDiffeomorph_prod hd (Diffeomorph.refl _ _ _).isLocalDiffeomorph
  over _ := rfl
  orbits b := by
    refine ⟨H, h, fun x y ↦ ?_⟩
    change (q x, b) = (q y, b) ↔ _
    rw [Prod.mk.injEq, and_iff_left rfl, eq_comm, hq.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]

end IsUpperFamilyCover

namespace InouePlus

variable (P : InouePlus)

theorem familyCover : IsUpperFamilyCover 𝓘(ℂ, (ℂ × ℂ) × ℂ) P.parameter P.proj where
  onto := P.quotient.surjective
  covering := P.quotient.isCoveringMap
  chart := P.proj_local
  over := P.parameter_proj
  orbits u := by
    refine ⟨(P.atParam u).extension.group, (P.atParam u).extension.expanding, fun x y ↦ ?_⟩
    rw [P.proj_fixed_iff]
    exact orbitProjection_eq_iff _

theorem pullbackCover [T2Space B] [LocallyCompactSpace B] [IsManifold 𝓘(ℂ, ℂ) ∞ B]
    {f : B → ℂ} (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f) :
    IsUpperFamilyCover 𝓘(ℂ, (ℂ × ℂ) × ℂ) (P.toBase hf) (P.coverMap hf) where
  onto := (P.pullback_quotient hf).surjective
  covering := (P.pullback_quotient hf).isCoveringMap
  chart := P.coverMap_local hf
  over := P.toBase_cover hf
  orbits b := by
    obtain ⟨H, hH, h⟩ := P.familyCover.orbits (f b)
    refine ⟨H, hH, fun x y ↦ ?_⟩
    rw [← h x y]
    constructor
    · intro he
      have hi := congrArg (P.toFamily hf) he
      rw [P.toFamily_cover, P.toFamily_cover] at hi
      exact hi
    intro he
    apply P.pullback_ext hf
    · rw [P.toFamily_cover, P.toFamily_cover]
      exact he
    rw [P.toBase_cover, P.toBase_cover]

end InouePlus

end ComplexGeometry
