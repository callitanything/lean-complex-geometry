module

import ComplexGeometry.Manifold.Immersion.UniqueImmersion
public import ComplexGeometry.Curve.Normalization.Basic
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
import ComplexGeometry.Manifold.Immersion.SurjectiveGerms

/-!
# Local defects of a curve normalization
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X} {x : X} {b : B}

namespace IsCurveNormalization

variable (h : IsCurveNormalization E S i)

/-- The vector space of functions on the branches modulo functions from the surface. -/
abbrev defect (x : X) := fiberQuotient h.holomorphic x

/-- The delta invariant, used below only after proving finite dimensionality. -/
def delta (x : X) : ℕ := finrank ℂ (h.defect x)

include h in
theorem unique_immersion (hs : x ∈ S → IsHolomorphicSliceAt ℂ ℂ E S x) :
    Subsingleton ↥(i ⁻¹' {x}) ∧ ∀ b, i b = x → Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b) := by
  constructor
  · constructor
    rintro ⟨a,ha⟩ ⟨c,hc⟩
    change i a = x at ha
    subst ha
    exact Subtype.ext (h.unique a (hs (h.mem a)) c hc).symm
  · rintro b rfl
    exact h.immersion b (hs (h.mem b))

theorem card_le_delta_add_one [FiniteDimensional ℂ (h.defect x)] :
    Nat.card ↥(i ⁻¹' {x}) ≤ h.delta x + 1 :=
  card_le_finrank_fiberQuotient_add_one h.holomorphic (h.finite x)

theorem card_eq_delta_add_one_iff (hx : x ∈ S) [FiniteDimensional ℂ (h.defect x)] :
    Nat.card ↥(i ⁻¹' {x}) = h.delta x + 1 ↔ ExtendsEqualValues h.holomorphic x :=
  card_eq_finrank_fiberQuotient_add_one_iff h.holomorphic (h.finite x) (h.exists_point hx)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] (d : finrank ℂ E = 2)

include d in
theorem subsingleton_defect_iff (x : X) :
    Subsingleton (h.defect x) ↔ (x ∈ S → IsHolomorphicSliceAt ℂ ℂ E S x) := by
  change Subsingleton (fiberQuotient h.holomorphic x) ↔ _
  rw [subsingleton_fiberQuotient_iff,surjective_fiberPullback_iff]
  refine ⟨?_,h.unique_immersion⟩
  rintro ⟨hu,hd⟩ hx
  obtain ⟨b,rfl⟩ := h.exists_point hx
  rw [← h.range_eq]
  let e : E ≃ₗ[ℂ] ℂ × ℂ := LinearEquiv.ofFinrankEq _ _ (by simp [d,finrank_prod])
  apply isHolomorphicSliceAt_of_unique_immersion h.holomorphic e h.proper.isClosedMap _ (hd b rfl)
  intro c hc
  exact congrArg Subtype.val (hu.elim (⟨c,hc⟩ : ↥(i ⁻¹' {i b})) ⟨b,rfl⟩)

end IsCurveNormalization

end ComplexGeometry
