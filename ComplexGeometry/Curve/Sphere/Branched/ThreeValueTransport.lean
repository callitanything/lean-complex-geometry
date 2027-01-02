module
import ComplexGeometry.Curve.Map.MultiplicityComposition
import ComplexGeometry.Curve.Sphere.ThreePointNormalization
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import ComplexGeometry.Curve.Sphere.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Transporting three distinguished values to a genus-zero curve -/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

open scoped Classical in
/-- Transport a finite sphere map and its three-value multiplicity formula to the chosen points. -/
theorem exists_threeValueMap_of_sphere (hg : curveGenus B = 0)
    (a b c : B) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (m0 mi m1 : ℕ) (β : RiemannSphere → RiemannSphere)
    (hβ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ β) (hβsurj : Surjective β)
    (hβfin : ∀ y, (β ⁻¹' {y}).Finite)
    (horder : ∀ x, localMultiplicity β x =
      if β x = ↑(0 : ℂ) then m0 else if β x = infinity then mi
      else if β x = ↑(1 : ℂ) then m1 else 1) :
    ∃ q : RiemannSphere → B, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q ∧ IsClosedMap q ∧
      Surjective q ∧ (∀ y, (q ⁻¹' {y}).Finite) ∧
      ∀ x, localMultiplicity q x =
        if q x = a then m0 else if q x = b then mi else if q x = c then m1 else 1 := by
  obtain ⟨e,ea,eb,ec⟩ := exists_sphere_diffeomorph_three_points hg a b c hab hac hbc
  let q : RiemannSphere → B := e.symm ∘ β
  have hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q := e.symm.contMDiff.comp hβ
  have hqsurj : Surjective q := e.symm.surjective.comp hβsurj
  have hiff (x : RiemannSphere) (y : B) : q x = y ↔ β x = e y := by
    change e.symm (β x) = y ↔ β x = e y
    constructor
    · intro h
      have h' := congrArg e h
      simpa using h'
    · intro h
      rw [h, e.symm_apply_apply]
  have hqfin (y : B) : (q ⁻¹' {y}).Finite := by
    have heq : (q ⁻¹' {y}) = β ⁻¹' {e y} := by
      ext x
      exact hiff x y
    rw [heq]
    exact hβfin (e y)
  refine ⟨q,hq,hq.continuous.isClosedMap,hqsurj,hqfin,?_⟩
  intro x
  have h0 : q x = a ↔ β x = ↑(0 : ℂ) := by simpa only [ea] using hiff x a
  have hi : q x = b ↔ β x = infinity := by simpa only [eb] using hiff x b
  have h1 : q x = c ↔ β x = ↑(1 : ℂ) := by simpa only [ec] using hiff x c
  rw [show localMultiplicity q x = localMultiplicity β x from
    localMultiplicity_post_diffeomorph β e.symm x (hβ x), horder x]
  simp only [h0,hi,h1]
end ComplexGeometry
