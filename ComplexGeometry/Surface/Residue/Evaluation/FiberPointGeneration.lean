module

import ComplexGeometry.Surface.Residue.Horizontal.DivisorPointBound
import ComplexGeometry.Surface.Residue.Evaluation.FiberPrincipalParts
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Boundary
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import Mathlib.RingTheory.PicardGroup

/-!
# A uniform number of horizontal points ensuring local generation by principal parts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits LineCocycle LineCocycle.IsDefiningSection

universe u

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (hpr : IsProperMap p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

include e hpr hc in
/-- On a fixed surface a single number of points per component suffices.
Only the intersection with the specified fiber enters the hypothesis. -/
theorem exists_point_bound_principalPartsBoundary :
    ∃ n : ℕ, 0 < n ∧ ∀ {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}
      {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
      {j : D → X} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
      (he : Topology.IsClosedEmbedding j)
      (hd : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y)),
      ((p ∘ j) ⁻¹' {b}).Finite →
      (∀ C : ↥(divisorComponents (fiberDivisorSection hp b)),
        ∃ x : Fin n → X, Injective x ∧ ∀ r, x r ∈ C.val ∧ x r ∈ range j) →
      ∀ᶠ z in 𝓝 b, Surjective (moduleStalkMap z (principalPartsBoundary hj hs he hd hp)) := by
  have d : Module.finrank ℂ E = 2 := by rw [e.finrank_eq, Module.finrank_prod]; simp
  have hD : IsCompactDivisor (fiberDivisorSection hp b) :=
    ⟨hc,by rw [fiberDivisor_support]; exact hpr.isCompact_preimage isCompact_singleton⟩
  obtain ⟨n,hn,ht⟩ := IsCompactDivisor.exists_point_bound_cohomology_one.{0,u} hD d
  refine ⟨n,hn,?_⟩
  intro ι L s D _ _ _ j hj hs he hd hf hz
  apply eventually_surjective_principalPartsBoundary hj hs he hd hp hpr b hc
  apply ht s
  · apply (hf.image j).subset
    rintro x ⟨hx,hx'⟩
    obtain ⟨y,rfl⟩ := (hs.zero_iff x).mp hx'
    exact ⟨y,(fiberDivisorSection_zero_iff hp b _).mp hx,rfl⟩
  · intro C
    obtain ⟨x,hx,hh⟩ := hz C
    exact ⟨x,hx,fun r ↦ ⟨(hh r).1,(hs.zero_iff _).mpr (hh r).2⟩⟩

end ComplexGeometry
