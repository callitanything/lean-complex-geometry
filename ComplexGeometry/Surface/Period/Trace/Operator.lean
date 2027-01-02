module

public import ComplexGeometry.Surface.Period.Trace.Fields
public import TauCeti.Geometry.Manifold.Complex.DdbarForm.Basic
import ComplexGeometry.Surface.Period.Potential.RealDC
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# The scalar trace operator on smooth real functions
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

def scalarValue (u : M → ℝ) : M → ℝ :=
  -formTrace (values v) ((2 : ℝ) • ddbarForm E u)

omit [T2Space M] [CompactSpace M] in
theorem scalarValue_apply (u : M → ℝ) (x : M) :
    scalarValue v u x = - ∑ i, 2 * ((ddbarForm E u : RoughForm J M ℝ 2) x) (![values v i x,I • values v i x] : Fin 2 → E) := rfl

omit [T2Space M] [CompactSpace M] in
theorem smooth_scalarValue {u : M → ℝ} (hu : ContMDiff J 𝓘(ℝ) ∞ u) :
    ContMDiff J 𝓘(ℝ) ∞ (scalarValue v u) := by
  obtain ⟨δ,-,he⟩ := exists_real_dC hu
  unfold scalarValue
  rw [← he]
  exact (smooth_trace v (derivative_smooth δ).1).neg

def scalarOp : Smooth →ₗ[ℝ] Smooth where
  toFun u := ⟨_, smooth_scalarValue v u.contMDiff⟩
  map_add' u w := by
    ext x
    change scalarValue v ((u : M → ℝ) + w) x = scalarValue v u x + scalarValue v w x
    rw [scalarValue_apply, scalarValue_apply,scalarValue_apply,
      ddbarForm_add ((u.contMDiff x).of_le (by simp)) ((w.contMDiff x).of_le (by simp))]
    simp [mul_add,Finset.sum_add_distrib, add_comm]
  map_smul' c u := by
    ext x
    change scalarValue v (c • (u : M → ℝ)) x = c * scalarValue v u x
    rw [scalarValue_apply, scalarValue_apply,ddbarForm_smul]
    simp [Finset.mul_sum, mul_left_comm]

omit [T2Space M] [CompactSpace M] in
theorem scalarOp_apply (u : Smooth) (x : M) : scalarOp v u x = scalarValue v u x := rfl

omit [T2Space M] [CompactSpace M] in
theorem scalarOp_const (c : ℝ) : scalarOp v ((ContMDiffMap.const c : Smooth)) = 0 := by
  ext x
  rw [scalarOp_apply]
  change scalarValue v (fun _ ↦ c) x = 0
  simp [scalarValue, ddbarForm_const, formTrace]

end ComplexGeometry.SurfaceAnalysis.Potentials
