module

public import ComplexGeometry.Fibration.Residue.PrincipalParts.Boundary

/-!
# Local representatives of classes and equality of principal parts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

namespace LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable {F : Type*} {D : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace D] [ChartedSpace F D] {j : D → M} (hj : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ j)
  {s : L.sections} (hs : IsDefiningSection s (range j))
variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ D]
  (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) j y))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : Type} [TopologicalSpace B] [ChartedSpace G B] {p : M → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,G) ∞ p)

namespace IsDefiningSection

variable (b : B)

theorem principalPartsBoundary_eq_iff {u v : moduleStalk ((holomorphicPushforward hp).obj
    ((holomorphicPushforward hj).obj (L.pullback hj).moduleSheaf)) b} :
    moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) u =
      moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) v ↔
    ∃ (U : Opens B) (hb : b ∈ U) (w : L.sectionsOn (fiberTube hp.continuous U)),
      moduleGerm ((holomorphicPushforward hp).obj
        ((holomorphicPushforward hj).obj (L.pullback hj).moduleSheaf)) hb
        (L.pullbackOn hj (fiberTube hp.continuous U) w) = u - v := by
  let g := (holomorphicPushforward hp).map (L.pullbackUnit hj)
  have hv {U : Opens B} (hb : b ∈ U) (w : L.sectionsOn (fiberTube hp.continuous U)) :
      moduleStalkMap b g (moduleGerm _ hb w) =
        moduleGerm _ hb (L.pullbackOn hj (fiberTube hp.continuous U) w) := by
    erw [moduleStalkMap_germ g]
    apply congrArg
    exact L.pullbackUnit_app hj w
  rw [← sub_eq_zero, ← map_sub, exact_stalk_principalPartsBoundary hj hs e he hd hp b (u - v)]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨U,_,hb,t,rfl⟩ := exists_moduleGerm w (show b ∈ (⊤ : Opens B) from Set.mem_univ _)
    exact ⟨U,hb,t,(hv hb t).symm.trans hw⟩
  · rintro ⟨U,hb,t,ht⟩
    exact ⟨moduleGerm _ hb t, (hv hb t).trans ht⟩

theorem exists_principalParts_of_epi (hgen : Epi (principalPartsBoundary hj hs e he hd hp))
    (u : moduleStalk (holomorphicFirstDirectImage hp) b) :
    ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
      moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) (moduleGerm _ hb v) = u := by
  obtain ⟨v,hv⟩ := surjective_moduleStalkMap b (principalPartsBoundary hj hs e he hd hp) u
  obtain ⟨U,_,hb,t,rfl⟩ := exists_moduleGerm v (show b ∈ (⊤ : Opens B) from Set.mem_univ _)
  exact ⟨U,hb,t,hv⟩

end IsDefiningSection

end LineCocycle

end ComplexGeometry
