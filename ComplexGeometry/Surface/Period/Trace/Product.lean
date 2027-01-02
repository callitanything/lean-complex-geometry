module

public import ComplexGeometry.Surface.Period.Trace.Operator
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar

/-!
# The product formula for the trace operator
-/

@[expose] public noncomputable section

open Complex Module Filter Function Set TopologicalSpace TauCeti
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison

open scoped ContDiff Manifold TauCeti.ComplexManifold Topology

namespace ComplexGeometry.SurfaceAnalysis.Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "J" => 𝓘(ℝ,E)

set_option maxHeartbeats 710000
set_option backward.isDefEq.respectTransparency false

variable {U : M → Opens M} {z w : A (holomorphicAdditiveSheaf E M) U 1}
local notation "C" => 𝓘(ℝ,ℂ)
variable [T2Space M]

variable [CompactSpace M] {ι : Type} [Fintype ι] (e : ι → M → E)

local notation "Smooth" => C^∞⟮J, M; ℝ⟯
variable (v : ι → FieldSection E M)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [CompactSpace M] in
theorem ddbar_product {u g : M → ℝ} {x : M} (hu : ContMDiffAt J 𝓘(ℝ) 2 u x)
    (hg : ContMDiffAt J 𝓘(ℝ) 2 g x) (w : E) :
    ddbarForm E (u * g) x ![w,I • w] =
      u x * ddbarForm E g x ![w,I • w] + g x * ddbarForm E u x ![w,I • w] +
      ((mvfderiv J u x w : ℝ) * mvfderiv J g x w +
       (mvfderiv J u x (I • w : E) : ℝ) * mvfderiv J g x (I • w : E)) := by
  simp only [ddbarForm_apply_vecCons, manifoldLeviForm_mul_apply hu hg,
    map_smul, smul_eq_mul, StrongDual.extendRCLike_apply]
  norm_num [Complex.mul_im, Complex.mul_re]
  ring!

def gradPair (w : ι → M → E) (x : M)
    (ξ ζ : E →L[ℝ] ℝ) : ℝ :=
  ∑ i, (ξ (w i x) * ζ (w i x) + ξ (I • w i x) * ζ (I • w i x))

omit [T2Space M] [CompactSpace M] in
theorem scalar_mul (u g : Smooth) (x : M) :
    scalarOp v (u * g) x = u x * scalarOp v g x + g x * scalarOp v u x -
      2 * gradPair (values v) x (mvfderiv J u x) (mvfderiv J g x) := by
  change scalarValue v ((u : M → ℝ) * g) x = _
  rw [scalarOp_apply,scalarOp_apply]
  simp only [scalarValue_apply,ddbar_product ((u.contMDiff x).of_le (by simp))
    ((g.contMDiff x).of_le (by simp)),gradPair]
  simp only [mul_neg, Finset.mul_sum,← Finset.sum_neg_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring!

end ComplexGeometry.SurfaceAnalysis.Potentials
