module

import ComplexGeometry.Fibration.VerticalDivisor.ExceptionalFibers
public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberRatio
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import ComplexGeometry.LineBundle.Twist.Basic

/-!
# Direct images and plurigenera from the canonical order of a general fiber

The exceptional fibers need not be smooth or reduced. The second
statement allows a common multiple of the fiber orders.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E F : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p)
  [T2Space M] [T2Space B] [CompactSpace B] [PreconnectedSpace M] [Nontrivial B]
  {S : Set B} (hS : S.Finite)
  (hd : ∀ b ∉ S, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x))
  (hconn : ∀ b ∉ S, IsConnected (p ⁻¹' {b}))

include hpr hS hconn

theorem exists_canonical_directImage_formula
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order = 1) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj (canonicalLine E M).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧
        (∀ b, HasVerticalOrderAt hp (evaluationHom hp φ.hom) b 0) ∧
        (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
        (∀ b ∉ S, Q b = 0) ∧
        ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
          (holomorphicPushforward hp).obj ((canonicalLine E M).power k).moduleSheaf) ∧
          plurigenus E M k = Module.finrank ℂ (roundedLine A Q k).sections := by
  have htriv : ∀ b, ∀ hb : b ∉ S,
      (canonicalLine E M).IsTrivialOnRegularFiber e hp b (hd b hb) := by
    intro b hb
    exact (isTrivialOnRegularFiber_canonical_iff e hp b (hd b hb)).mpr (ht b hb)
  obtain ⟨A, φ, Q, hQ, hbound, horder, hne, hzero, himage⟩ :=
    exists_roundedLine_off_discrete e hp hpr hS.isClosed hS.isDiscrete hd hconn htriv
  refine ⟨A, φ, Q, hQ, hbound, horder, hne, hzero, ?_⟩
  intro k
  refine ⟨(himage k).1, ?_⟩
  unfold plurigenus
  rw [← canonicalLine_sections]
  exact (himage k).2

theorem exists_canonicalPower_directImage_formula (d : ℕ)
    (ht : ∀ b, ∀ hb : b ∉ S, (regularFiberAtlas e hp b (hd b hb)).order ∣ d) :
    ∃ (A : LineCocycle ℂ B B) (φ : A.moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E M).power d).moduleSheaf)
      (Q : Function.locallyFinsupp B ℚ),
        (∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b)) ∧
        (∀ b, 0 ≤ Q b ∧ Q b < 1) ∧
        (∀ b, HasVerticalOrderAt hp (evaluationHom hp φ.hom) b 0) ∧
        (∀ x, p x ∉ S → (evaluationHom hp φ.hom).val x ≠ 0) ∧
        (∀ b ∉ S, Q b = 0) ∧
        ∀ k : ℕ, Nonempty ((roundedLine A Q k).moduleSheaf ≅
          (holomorphicPushforward hp).obj ((canonicalLine E M).power ((d * k : ℕ) : ℤ)).moduleSheaf) ∧
          plurigenus E M (d * k) = Module.finrank ℂ (roundedLine A Q k).sections := by
  have htriv : ∀ b, ∀ hb : b ∉ S,
      ((canonicalLine E M).power d).IsTrivialOnRegularFiber e hp b (hd b hb) := by
    intro b hb
    apply (isTrivialOnRegularFiber_canonicalPower_iff e hp b (hd b hb) d).mpr
    exact_mod_cast ht b hb
  obtain ⟨A, φ, Q, hQ, hbound, horder, hne, hzero, himage⟩ :=
    exists_roundedLine_off_discrete e hp hpr hS.isClosed hS.isDiscrete hd hconn htriv
  refine ⟨A, φ, Q, hQ, hbound, horder, hne, hzero, ?_⟩
  intro k
  have hpow : ((canonicalLine E M).power d).power k =
      (canonicalLine E M).power ((d * k : ℕ) : ℤ) := by
    rw [power_power]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · simpa only [hpow] using (himage k).1
  · unfold plurigenus
    rw [← canonicalLine_sections]
    rw [← hpow]
    exact (himage k).2

end ComplexGeometry.LineCocycle
