module

import ComplexGeometry.Surface.Anticanonical.TransverseSection
import ComplexGeometry.Divisor.DefiningSection.Transport
import ComplexGeometry.LineBundle.Picard.Order
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Section.Jacobian.Section
public import ComplexGeometry.Surface.Divisor.Component.ReducedCurveLine

/-!
# An anticanonical ramification curve in the third power
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
theorem weightedJacobianLine_iso_of_anticanonical (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (n : ℕ) :
    Nonempty ((H.weightedJacobianLine n).Iso (H.power ((n : ℤ) + 1))) := by
  obtain ⟨f⟩ := hK
  rw [← picardClass_eq_iff,weightedJacobianLine,picardClass_tensor,
    f.picardClass_eq,picardClass_power,picardClass_power,picardClass_power,← zpow_add]
  congr 1
  omega

theorem exists_ramification_cubic (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (k : Basis (Fin 2) ℂ E) :
    ∃ (e : (H.weightedJacobianLine 2).Iso (H.power 3)) (v : (H.power 3).sections),
      v = e.sectionsEquiv (weightedJacobian k s t u) ∧ v.val a ≠ 0 ∧
      IsDefiningSection v {x | (weightedJacobian k s t u).val x = 0} := by
  obtain ⟨e⟩ : Nonempty ((H.weightedJacobianLine 2).Iso (H.power 3)) :=
    weightedJacobianLine_iso_of_anticanonical hK 2
  exact ⟨e,_,rfl,(e.sectionsEquiv_zero_iff _ _).not.mpr
    (weightedJacobian_ne_at_center hu hp hs hn ha hv k),
    (isDefiningSection_weightedJacobian hu hp hs hn ha hv k).map_iso e⟩

end ComplexGeometry.LineCocycle
