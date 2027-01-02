module

import ComplexGeometry.Surface.Fibration.VerticalField.WeightedField
import ComplexGeometry.Manifold.VectorField.TransverseFiber
public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector
import ComplexGeometry.Manifold.VectorField.ContinuousVelocity
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# A global tangent field with the prescribed vertical germs
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Bundle Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [FiniteDimensional ℂ E] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (s : B → ℂ)
  [CompactSpace X] [T2Space X] [T2Space B]

/-- The second summand has nonzero projection wherever it is nonzero.
At a critical point the first summand keeps its original germ. -/
theorem exists_field_with_vertical_germs {b : B}
    (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hU : ∀ x, U.val x ≠ 0)
    (hs : ∀ i, ContinuousOn (R.coeff s i) (R.domain i))
    (hb : ∀ x, s x = 0 → x = b) :
    ∃ V : ∀ x : X, TangentSpace 𝓘(ℂ,E) x,
      (Continuous fun x ↦ TotalSpace.mk' E x (V x)) ∧
      (∀ x, V x = 0 ↔ modelDifferential E ℂ p x = 0) ∧
      ∀ y, modelDifferential E ℂ p y = 0 →
        ∃ (i : κ) (c : X → ℂ), p y ∈ R.domain i ∧ U.val y ≠ 0 ∧ ContinuousAt c y ∧
          c y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector hp R U e i z := by
  obtain ⟨W,hW,hw,hw',hz⟩ := exists_transverse_field_of_regular_fiber hp e hr
  let A := weightedVerticalField hp R U e s
  refine ⟨fun x ↦ (A + W) x, continuous_tangent_iff_chartVelocity.mpr
    (fun x ↦ continuousAt_chartVelocity_add
      (continuousAt_chartVelocity_weightedVerticalField hp R U e s hs (hU x)) (hW x)),?_,?_⟩
  · intro x
    change A x + W x = 0 ↔ _
    have hA : A x = 0 ↔ _ := weightedVerticalField_eq_zero_iff hp R U e s (hU x)
    constructor
    · intro h
      have hd := congrArg (modelDifferential E ℂ p x) h
      rw [map_add,map_zero,show modelDifferential E ℂ p x (A x) = 0 from
        modelDifferential_weightedVerticalField hp R U e s x,zero_add] at hd
      have h0 := hw' x hd
      rw [h0,add_zero] at h
      exact (hA.mp h).resolve_left fun hh ↦ hw x (hb _ hh) h0
    · intro h
      rw [hA.mpr (.inr h),(hz x h).self_of_nhds,add_zero]
  · intro y hy
    let i := R.indexAt (p y)
    have hi : p y ∈ R.domain i := R.mem_domain _
    have hm := (R.domain i).isOpen.mem_nhds hi
    refine ⟨i,R.coeff s i ∘ p,hi,hU y,((hs i).continuousAt hm).comp (hp y).continuousAt,?_,?_⟩
    · intro h
      have he := hb _ ((R.coeff_eq_zero_iff s hi).mp h)
      exact LinearMap.surjective_iff_ne_zero.mp
        (show Surjective (modelDifferential E ℂ p y) from hr y he) hy
    · filter_upwards [hz y hy,(hp y).continuousAt.eventually hm] with z h0 hzi
      change A z + W z = _
      rw [h0,add_zero]
      exact weightedVerticalField_in_frame hp R U e s (show p z ∈ R.domain i from hzi)

end ComplexGeometry
