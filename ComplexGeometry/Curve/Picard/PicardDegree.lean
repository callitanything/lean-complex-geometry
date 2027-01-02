module

public import ComplexGeometry.Curve.Divisor.DivisorPresentation
public import ComplexGeometry.Curve.Point.Divisor
import ComplexGeometry.Curve.RiemannRoch.DivisorIndex

/-!
# The degree homomorphism on the Picard group of a compact connected curve

Choose a divisor representative and sum its coefficients. The change of
index proves independence of the representative. The map splits after
a choice of one point.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]

open CurveDivisor

namespace PicardGroup

/-- A divisor representing a given class. Its degree is canonical. -/
def representingDivisor (a : PicardGroup ℂ B) : Function.locallyFinsupp B ℤ :=
  ((CurveDivisor.surjective_toPicard B) a).choose.toAdd

theorem picardClass_representingDivisor (a : PicardGroup ℂ B) :
    (line (representingDivisor a)).picardClass = a := by
  exact ((CurveDivisor.surjective_toPicard B) a).choose_spec

theorem degree_representingDivisor_eq {a : PicardGroup ℂ B}
    {D : Function.locallyFinsupp B ℤ} (h : (line D).picardClass = a) :
    CurveDivisor.degree (representingDivisor a) = CurveDivisor.degree D := by
  exact LineCocycle.degree_eq_of_divisor_picardClass_eq
    ((picardClass_representingDivisor a).trans h.symm)

variable (B) in
/-- Sum the coefficients of any divisor representing the class. -/
def degree : PicardGroup ℂ B →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (CurveDivisor.degree (representingDivisor a))
  map_one' := by
    change Multiplicative.ofAdd (CurveDivisor.degree (representingDivisor 1)) =
      Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    have hzero : (line (0 : Function.locallyFinsupp B ℤ)).picardClass = 1 :=
      (CurveDivisor.toPicard B).map_one
    rw [degree_representingDivisor_eq hzero, map_zero]
  map_mul' := by
    intro a b
    change Multiplicative.ofAdd (CurveDivisor.degree (representingDivisor (a * b))) =
      Multiplicative.ofAdd (CurveDivisor.degree (representingDivisor a) +
        CurveDivisor.degree (representingDivisor b))
    apply congrArg Multiplicative.ofAdd
    have hrep : (line (representingDivisor a + representingDivisor b)).picardClass = a * b := by
      rw [picardClass_add, picardClass_representingDivisor, picardClass_representingDivisor]
    rw [degree_representingDivisor_eq hrep, map_add]

theorem degree_divisor (D : Function.locallyFinsupp B ℤ) :
    degree B (line D).picardClass = Multiplicative.ofAdd (CurveDivisor.degree D) := by
  exact congrArg Multiplicative.ofAdd (degree_representingDivisor_eq rfl)

theorem degree_pow_point (b : B) (n : ℤ) :
    degree B ((line (point b)).picardClass ^ n) = Multiplicative.ofAdd n := by
  rw [← picardClass_zsmul, degree_divisor, map_zsmul, degree_point]
  simp

theorem surjective_degree (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] :
    Surjective (degree B) := by
  let b : B := Classical.choice inferInstance
  intro n
  refine ⟨(line (point b)).picardClass ^ n.toAdd, ?_⟩
  rw [degree_pow_point]
  rfl

end PicardGroup

end ComplexGeometry
