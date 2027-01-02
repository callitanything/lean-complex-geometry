module

public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# The total transform identity in fixed holomorphic frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

theorem strictTransform_coeff_mul (p : PointBlowup e a) :
    ∀ᶠ q in 𝓝 p,
      (strictTransformLine e a s).coeff (strictTransform e a s hs).val
          ((strictTransformLine e a s).indexAt p) q *
        ((exceptionalLine e a).coeff (exceptionalSection e a).val
          ((exceptionalLine e a).indexAt p) q) ^ (L.multiplicityAt s a).toNat =
      L.coeff s.val (L.indexAt (blowdown e a p)) (blowdown e a q) := by
  let D := exceptionalLine e a
  filter_upwards [(D.domain _).isOpen.mem_nhds (D.mem_domain p)] with q hq
  have hn : (exceptionalLine e a).factor ((exceptionalLine e a).indexAt q)
      ((exceptionalLine e a).indexAt p) q ≠ 0 := D.factor_ne_zero (D.mem_domain q) hq
  simp only [strictTransformLine,transformLine,homLine,tensor,power,pullback,
    coeff,comp_apply,zpow_neg,zpow_one,zpow_natCast,mul_pow]
  rw [← strictTransform_mul e a s hs q]
  field_simp

end PointBlowup

end ComplexGeometry
