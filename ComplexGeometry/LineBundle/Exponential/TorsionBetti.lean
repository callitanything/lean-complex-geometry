module

import ComplexGeometry.LineBundle.Exponential.PrimitiveTorsion
import ComplexGeometry.Manifold.Topology.CompactHomology
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.LineBundle.Exponential.Range
import ComplexGeometry.Topology.Cohomology.Integral.PrimitivePeriod

/-!
# Lines of prescribed order and zero integral first Chern class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]

variable (E) in
/-- The primitive period makes the order exact, even at a composite exponent. -/
theorem exists_firstChern_eq_zero_orderOf (hb : 0 < firstBettiNumber X) {n : ℕ} (hn : 0 < n) :
    ∃ L : LineCocycle E X X, L.firstChern = 0 ∧ orderOf L.picardClass = n := by
  let := moduleFinite_integralHomology_compact E X 1
  obtain ⟨a,z,ha⟩ := Singular.exists_integral_period_one X hb
  let u := (n : ℂ)⁻¹ • singularToHolomorphic E X (Int.castRingHom ℂ).toAddMonoidHom 1 a
  obtain ⟨L,hL⟩ := PicardGroup.exists_presentation (PicardGroup.exponentialClass u)
  refine ⟨L,?_,?_⟩
  · rw [← PicardGroup.chernClass_picardClass,hL, PicardGroup.chernClass_exponentialClass]
  · rw [hL]
    exact PicardGroup.orderOf_exponentialClass_div a z ha hn

end ComplexGeometry.LineCocycle
