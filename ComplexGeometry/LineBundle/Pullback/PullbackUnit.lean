module

public import ComplexGeometry.Fibration.DirectImage.Adjunction

/-!
# The canonical map of a line to the direct image of its pullback
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable {κ : Type*} (K : LineCocycle E M κ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

/-- Restrict the line along a holomorphic map. -/
def pullbackUnit : K.moduleSheaf ⟶ (holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf :=
  directMap hi (Hom.identity (K.pullback hi))

theorem pullbackUnit_app {U : Opens M} (t : K.sectionsOn U) :
    (show (K.pullback hi).sectionsOn (fiberTube hi.continuous U) from
      (K.pullbackUnit hi).val.app (op U) t) = K.pullbackOn hi U t := by
  apply Subtype.ext
  funext x
  rw [pullbackUnit,directMap_apply,Hom.identity_apply,one_mul,pullbackOn_apply]

theorem pullbackUnit_eq_zero_iff {U : Opens M} (t : K.sectionsOn U) :
    (K.pullbackUnit hi).val.app (op U) t = 0 ↔ ∀ x : U, x.val ∈ range i → t.val x = 0 := by
  change (show (K.pullback hi).sectionsOn (fiberTube hi.continuous U) from
    (K.pullbackUnit hi).val.app (op U) t) = 0 ↔ _
  rw [pullbackUnit_app]
  constructor
  · rintro h ⟨x,hx⟩ ⟨b,rfl⟩
    exact congrFun (congrArg Subtype.val h) ⟨b,hx⟩
  · intro h
    apply Subtype.ext
    funext x
    exact h (tubeProjection hi.continuous U x) (mem_range_self _)

end LineCocycle

end ComplexGeometry
