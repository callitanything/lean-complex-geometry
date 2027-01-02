module

import ComplexGeometry.Fibration.Canonical.CanonicalOrderFormula
import ComplexGeometry.Fibration.DirectImage.TrivialEvaluation
import ComplexGeometry.Fibration.Sphere.Canonical.RoundedLine
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Fibration.Canonical.ProportionalFiber
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.RationalDegree
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
import ComplexGeometry.Curve.Degree.NonpositiveDegree
import ComplexGeometry.Fibration.Evaluation.Ratio.RatioSupport
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLineDegree
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples
import ComplexGeometry.Fibration.Evaluation.Power.EvaluationPowerTest

/-!
# The canonical formula over the Riemann sphere

The proper map supplies all data. At rational degree zero the remaining
section is an actual pluricanonical form. Its fiber ratios vanish and
its zero locus decides whether the canonical class has finite order.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology ENat Classical

namespace ComplexGeometry.RiemannSphere

open LineCocycle CurveDivisor CategoryTheory

variable {E F : Type*} {M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {p : M → RiemannSphere} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  [T2Space M] [ConnectedSpace M]
  {S : Set RiemannSphere} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

include hpr hS hconn

theorem exists_canonical_formula
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = 1) :
    ∃ (A : LineCocycle ℂ RiemannSphere RiemannSphere) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E M).moduleSheaf)
      (Q : Function.locallyFinsupp RiemannSphere ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧ (∀ b ∉ S, Q b = 0) ∧
        (∀ k : ℕ, plurigenus E M k = (roundedDegree Q A.degree k + 1).toNat) ∧
        (kodairaDimension E M =
          if rationalDegree Q A.degree < 0 then ⊥
          else if 0 < rationalDegree Q A.degree then 1 else 0) ∧
        (canonicalOrder E M =
          if rationalDegree Q A.degree = 0 ∧
            ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b) then
              commonDenominator Q else 0) ∧
        (rationalDegree Q A.degree = 0 →
          (∀ k : ℕ, plurigenus E M k = if commonDenominator Q ∣ k then 1 else 0) ∧
          ∃ r : ((canonicalLine E M).power (commonDenominator Q)).sections,
            r ≠ 0 ∧ (∀ b, HasFiberRatioAt hp r b 0) ∧
            ((∀ x, r.val x ≠ 0) ↔ ∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b (Q b))) := by
  obtain ⟨A, φ, Q, hQ, hbound, hzero, hdim, hkod, horder, ψ, hψ, hψne⟩ :=
    exists_canonical_order_formula e hp hpr hS hd hconn ht
  have htriv : (clearedLine A Q).IsTrivial ↔ rationalDegree Q A.degree = 0 :=
    isTrivial_clearedLine_iff A Q
  have htor : (clearedLine A Q).IsTorsion ↔ rationalDegree Q A.degree = 0 := by
    constructor
    · intro hh
      exact (degree_clearedLine_zero_iff A Q).mp hh.degree_eq_zero
    · intro hz
      refine ⟨1, by decide, ?_⟩
      simpa only [Nat.cast_one, power_one] using htriv.mpr hz
  refine ⟨A, φ, Q, hQ, hbound, hzero, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hdim k]
    exact finrank_roundedLine A Q k
  · by_cases hn : rationalDegree Q A.degree < 0
    · simpa [hn] using hkod
    · by_cases hp : 0 < rationalDegree Q A.degree
      · simpa [hn, hp] using hkod
      · have hz : rationalDegree Q A.degree = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        have hT := htor.mpr hz
        simpa [hn, hp, hT] using hkod
  · by_cases hz : rationalDegree Q A.degree = 0
    · have hclass : (clearedLine A Q).picardClass = 1 :=
        (picardClass_eq_one_iff _).mpr (htriv.mpr hz)
      simpa [hz, hclass] using horder
    · have hn : ¬ (clearedLine A Q).IsTorsion := fun hh ↦ hz (htor.mp hh)
      have hord : orderOf (clearedLine A Q).picardClass = 0 :=
        orderOf_eq_zero_iff.mpr (fun hf ↦ hn ((clearedLine A Q).isTorsion_iff_isOfFinOrder.mpr hf))
      simpa [hz, hord] using horder
  · intro hz
    refine ⟨?_, ?_⟩
    · intro k
      rw [hdim k]
      exact finrank_roundedLine_of_zero_degree A Q k hz
    · obtain ⟨r, hr, hrne⟩ := exists_section_of_trivial_directImage hp ψ hψ (htriv.mpr hz)
      have hr0 : r ≠ 0 := by
        let x : M := Classical.choice inferInstance
        obtain ⟨y, hy, hyn⟩ := ((hr (p x)).eq_zero_iff ⟨x, rfl⟩).mp rfl
        intro hh
        exact hyn (by simp [hh])
      refine ⟨r, hr0, hr, ?_⟩
      have he : (∀ x, r.val x ≠ 0) ↔ ∀ x, (evaluationHom hp ψ.hom).val x ≠ 0 :=
        forall_congr' hrne
      exact he.trans hψne

end ComplexGeometry.RiemannSphere
