module

public import ComplexGeometry.Surface.Period.Trace.Operator
import ComplexGeometry.Manifold.DifferentialOperator.Index.Cokernel
public import Mathlib.Geometry.Manifold.Complex
public import ComplexGeometry.Surface.Period.Trace.Comparison
import ComplexGeometry.Surface.Period.Potential.RealDC

/-!
# Solving trace equations using the cokernel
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
theorem solve_of_coker (hi : finrank ℝ (Smooth ⧸ LinearMap.range (scalarOp v)) = 1) :
    SolvesTraces (values v) := by
  intro β γ hb hg
  let s : Smooth := ⟨_, smooth_trace v hb⟩
  let t : Smooth := ⟨_, smooth_trace v hg⟩
  obtain ⟨a,b,hab,u,hu⟩ := Scalar.solve_pair hi s t
  refine ⟨a,b,hab,u,u.contMDiff,?_⟩
  have eq : -formTrace (values v) ((2 : ℝ) • ddbarForm E (⇑u)) =
      a • formTrace (values v) β + b • formTrace (values v) γ :=
    congrArg DFunLike.coe hu
  have hadd (δ ε : RoughForm J M ℝ 2) :
      formTrace (values v) (δ + ε) = formTrace (values v) δ + formTrace (values v) ε := by
    simpa using trace_form_combo (values v) (β:=δ) (γ:=ε) 1 1
  rw [hadd, trace_form_combo, ← eq, neg_add_cancel]

theorem dc_closed (h : finrank ℂ E = 2)
    (hspan : ∀ x, ∀ l : E →ₗ[ℝ] ℝ, (∀ i, l (values v i x) = 0) → l = 0)
    (u : Smooth) (h0 : scalarOp v u = 0) :
    ∃ η : SmoothForm J M ℝ 1, mextDeriv η.val = 0 ∧
      ∀ x : M, ∀ w : E, η.val x ![w] = -(derivReal E (⇑u) x (I • w) : ℝ) := by
  obtain ⟨η,hη,hd⟩ := exists_real_dC u.contMDiff
  refine ⟨η,?_,hη⟩
  rw [hd]
  apply trace_zero_of_exact (values v) h hspan η hd.symm
  · intro x w z
    exact congrArg ((2 : ℝ) • ·) (ddbarForm_apply_I_smul (⇑u) x w z)
  · have hu : -formTrace (values v) ((2 : ℝ) • ddbarForm E (⇑u)) = 0 := congrArg DFunLike.coe h0
    exact neg_eq_zero.mp hu

end ComplexGeometry.SurfaceAnalysis.Potentials
