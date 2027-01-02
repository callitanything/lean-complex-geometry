module

import ComplexGeometry.Curve.Degree.DegreeTwoVanishing
import ComplexGeometry.Divisor.Reduced.ReducedRestrictionBound
import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Divisor.Reduced.ReducedSection
import ComplexGeometry.LineBundle.Picard.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import ComplexGeometry.Curve.Point.Powers

/-!
# Restriction of a square to a reduced member
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.IsReducedSection

open Module LineCocycle

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {ι : Type*} {H : LineCocycle E M ι} {s : H.sections} {a : M}
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B]

/-- A parametrization suffices. Only its range and the degree of the
pullback enter the estimate. -/
theorem finrank_square_le_of_basePoint {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (hg : curveGenus B ≠ 0) (hd : (H.pullback hi).degree = 1)
    (hr : H.IsReducedSection s (range i)) (ha : a ∈ range i)
    (hz : ∀ u : (H.power 2).sections, u.val a = 0) :
    finrank ℂ (H.power 2).sections ≤ finrank ℂ H.sections + 1 := by
  obtain ⟨e⟩ : Nonempty ((H.homLine (H.power 2)).Iso H) := by
    rw [← picardClass_eq_iff,homLine,picardClass_tensor,picardClass_dual,
      picardClass_power,show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,zpow_natCast,pow_two,
      inv_mul_cancel_left]
  rw [← (e.sectionsEquiv.restrictScalars ℂ).finrank_eq]
  apply hr.finrank_le_of_proportional
  rintro v ⟨_,⟨x,rfl⟩,hx⟩ u
  let T := (H.power 2).pullbackSections hi
  have ht : ((H.power 2).pullback hi).degree = 2 := by
    rw [pullback_power,degree_power,hd,mul_one]
  obtain ⟨y,rfl⟩ := ha
  have hn : T v ≠ 0 := fun h ↦ hx (congrArg (fun z ↦ z.val x) h)
  obtain ⟨c,hc⟩ := exists_smul_of_degree_two_vanishing (s := T v) (t := T u)
    (b := y) hg ht (hz v) (hz u) hn
  refine ⟨c, ?_⟩
  rintro _ ⟨w,rfl⟩
  exact congrArg (fun z ↦ z.val w) hc.symm

end ComplexGeometry.LineCocycle.IsReducedSection
