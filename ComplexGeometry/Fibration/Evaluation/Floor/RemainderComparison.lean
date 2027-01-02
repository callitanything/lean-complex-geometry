module

public import ComplexGeometry.Fibration.Evaluation.EvaluationHom
public import ComplexGeometry.Fibration.Evaluation.Floor.FloorRemainder
public import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedLine
import ComplexGeometry.Fibration.Evaluation.Rounding.RoundedImage
import ComplexGeometry.Curve.Divisor.DivisorClass
import ComplexGeometry.Fibration.Evaluation.Floor.RemainderClass

/-!
# Identifying the remaining line with the line of evaluation multipliers

In terms of the preferred frames this isomorphism acts as the identity.
Only the factors along neighborhoods of the diagonal are compared.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory CurveDivisor

variable {E ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T1Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {L : LineCocycle E M ι} {A : LineCocycle ℂ B κ}
  (ho : IsOpenMap p) (hc : IsClosedMap p) (hs : Surjective p)
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj L.moduleSheaf)
  {Q : Function.locallyFinsupp B ℚ} (h : ∀ b, HasFiberRatioAt hp (evaluationHom hp φ.hom) b (Q b))

omit [T1Space B] in
theorem exists_iso_floorRemainderLine (k : ℕ) :
    ∃ θ : (floorRemainderLine ho hc hs h k).Iso
        (((roundedLine A Q k).pullback hp).homLine (L.power k)),
      ∀ x, θ.hom.val x = 1 := by
  have hQ : ratioDivisor ho hc hs h = Q := by
    ext b
    exact ratioDivisor_apply ho hc hs h b
  have hf : floorDivisor ho hc hs h k = roundedDivisor Q k := by
    rw [floorDivisor_eq_roundedDivisor hp ho hs h k hc, hQ]
  let θ := isoOfFactorEq (floorRemainderLine ho hc hs h k)
    (((roundedLine A Q k).pullback hp).homLine (L.power k)) (by
      intro x
      filter_upwards [((A.pullback hp).domain ((A.pullback hp).indexAt x)).isOpen.mem_nhds
        ((A.pullback hp).mem_domain x)] with y hy
      simp only [floorRemainderLine, roundedLine, homLine, tensor, power, pullback,
        Function.comp_apply, zpow_neg_one, zpow_natCast]
      have hfac : (line (floorDivisor ho hc hs h k)).factor
          ((line (floorDivisor ho hc hs h k)).indexAt (p y))
          ((line (floorDivisor ho hc hs h k)).indexAt (p x)) (p y) =
          (line (roundedDivisor Q k)).factor ((line (roundedDivisor Q k)).indexAt (p y))
          ((line (roundedDivisor Q k)).indexAt (p x)) (p y) := by
        exact congrArg (fun D ↦ (line D).factor ((line D).indexAt (p y))
          ((line D).indexAt (p x)) (p y)) hf
      change ((line (floorDivisor ho hc hs h k)).factor
        ((line (floorDivisor ho hc hs h k)).indexAt (p y))
        ((line (floorDivisor ho hc hs h k)).indexAt (p x)) (p y))⁻¹ *
        ((A.factor (A.indexAt (p y)) (A.indexAt (p x)) (p y))⁻¹ *
          L.factor (L.indexAt y) (L.indexAt x) y) ^ k =
        (A.factor (A.indexAt (p y)) (A.indexAt (p x)) (p y) ^ k *
          (line (roundedDivisor Q k)).factor ((line (roundedDivisor Q k)).indexAt (p y))
          ((line (roundedDivisor Q k)).indexAt (p x)) (p y))⁻¹ *
        L.factor (L.indexAt y) (L.indexAt x) y ^ k
      simp only [hfac, mul_pow, mul_inv_rev, inv_pow]
      exact (mul_assoc (G := ℂ) _ _ _).symm)
  exact ⟨θ, fun _ ↦ rfl⟩

end ComplexGeometry.LineCocycle
