module

public import ComplexGeometry.Surface.Period.Trace.Product
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Iterated commutators and differential order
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

omit [T2Space M] [CompactSpace M] in
theorem scalar_comm (u g : Smooth) (x : M) :
    smulCommutator ℝ u (scalarOp v) g x =
      g x * scalarOp v u x - 2 * gradPair (values v) x (mvfderiv J u x) (mvfderiv J g x) := by
  rw [smulCommutator_apply_apply]
  change scalarOp v (u * g) x - u x * scalarOp v g x = _
  rw [scalar_mul]
  ring

omit [T2Space M] [CompactSpace M] in
theorem grad_mul (ξ : E →L[ℝ] ℝ) (g h : Smooth) (x : M) :
    gradPair (values v) x ξ (mvfderiv J (g * h) x) =
      g x * gradPair (values v) x ξ (mvfderiv J h x) +
      h x * gradPair (values v) x ξ (mvfderiv J g x) := by
  simp only [gradPair, ContMDiffMap.coe_mul,
    mvfderiv_mul (g.contMDiff.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp)),Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring!

omit [T2Space M] [CompactSpace M] in
theorem scalar_double_comm (u g h : Smooth) (x : M) :
    smulCommutator ℝ g (smulCommutator ℝ u (scalarOp v)) h x =
      -2 * gradPair (values v) x (mvfderiv J u x) (mvfderiv J g x) * h x := by
  rw [smulCommutator_apply_apply]
  change smulCommutator ℝ u (scalarOp v) (g * h) x - g x *
    smulCommutator ℝ u (scalarOp v) h x = _
  rw [scalar_comm,scalar_comm,grad_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
  ring

omit [T2Space M] [CompactSpace M] in
theorem scalar_differential : scalarOp v ∈ differentialOperators ℝ Smooth Smooth Smooth 2 := by
  apply (mem_differentialOperators_succ_iff).mpr
  intro u
  apply (mem_differentialOperators_succ_iff).mpr
  intro g
  apply (mem_differentialOperators_zero_iff).mpr
  intro b h
  ext x
  rw [scalar_double_comm]
  change _ = b x * smulCommutator ℝ g (smulCommutator ℝ u (scalarOp v)) h x
  rw [scalar_double_comm]
  change _ * (b x * h x) = _
  ring

end ComplexGeometry.SurfaceAnalysis.Potentials
