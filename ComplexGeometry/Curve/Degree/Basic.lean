module

public import ComplexGeometry.Curve.Picard.PicardDegree
public import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Curve.Divisor.Section.RootCriterion

/-!
# Degree of a holomorphic line on a compact connected smooth curve

The Picard group degree agrees with the divisor definition and, if a
nonzero section is given, with the total number of zeros counted with
multiplicity. Signed tensor powers are allowed.
-/

public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {B : Type} {ι κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  {L : LineCocycle ℂ B ι} {K : LineCocycle ℂ B κ}
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

/-- The sum of the coefficients of a divisor representing the line. -/
@[expose] def degree (L : LineCocycle ℂ B ι) : ℤ :=
  (PicardGroup.degree B L.picardClass).toAdd

theorem degree_eq_of_picardClass (h : L.picardClass = K.picardClass) :
    L.degree = K.degree := by
  simp only [degree, h]

theorem Iso.degree_eq (e : L.Iso K) : L.degree = K.degree := by
  exact degree_eq_of_picardClass e.picardClass_eq

/-- On a compact connected Hausdorff complex curve, the divisor line has the divisor degree. -/
@[simp] theorem degree_divisor (D : Function.locallyFinsupp B ℤ) :
    (CurveDivisor.line D).degree = CurveDivisor.degree D := by
  change (PicardGroup.degree B (CurveDivisor.line D).picardClass).toAdd = _
  rw [PicardGroup.degree_divisor]
  rfl

variable (L K)

/-- The degree of a tensor product is the sum of the degrees. -/
@[simp] theorem degree_tensor : (L.tensor K).degree = L.degree + K.degree := by
  change (PicardGroup.degree B (L.tensor K).picardClass).toAdd = _
  rw [picardClass_tensor, map_mul]
  rfl

@[simp] theorem degree_power (m : ℤ) : (L.power m).degree = m * L.degree := by
  change (PicardGroup.degree B (L.power m).picardClass).toAdd = _
  rw [picardClass_power, map_zpow]
  change m • L.degree = _
  exact zsmul_eq_mul _ _

@[simp] theorem degree_homLine : (L.homLine K).degree = K.degree - L.degree := by
  simp [homLine, degree_tensor, degree_power, sub_eq_add_neg, add_comm]

variable {L K}

theorem IsTrivial.degree_eq_zero (h : L.IsTrivial) : L.degree = 0 := by
  change (PicardGroup.degree B L.picardClass).toAdd = 0
  rw [(picardClass_eq_one_iff L).2 h, map_one]
  rfl

/-- The degree of a nonzero section's zero divisor is the degree of its line. -/
theorem degree_zeroDivisor {s : L.sections} (hs : s ≠ 0) :
    CurveDivisor.degree (L.zeroDivisor s hs) = L.degree := by
  obtain ⟨e, _⟩ := exists_iso_zeroDivisor hs
  exact (degree_divisor _).symm.trans e.degree_eq

theorem IsPointSection.degree_eq_one {s : L.sections} {b : B} (h : IsPointSection s b) :
    L.degree = 1 := by
  rw [← degree_zeroDivisor h.ne_zero, h.zeroDivisor_eq]
  exact CurveDivisor.degree_single b 1

end ComplexGeometry.LineCocycle
