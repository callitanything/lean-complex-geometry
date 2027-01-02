module

public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Coefficient
public import TauCeti.Geometry.Manifold.Complex.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Pullback of a form to a chart
-/

@[expose] public noncomputable section

open ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
namespace ComplexGeometry.SurfaceAnalysis.Primitive
set_option maxHeartbeats 1340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]
set_option Elab.async false
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,V)

variable (η : SmoothForm 𝓘(ℝ,E) M ℝ 1) {f : V → M} {z : V}

def inParam (η : SmoothForm J M ℝ 1) (f : V → M) (z : V) : V →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜:=ℝ) (E:=V) (F:=ℝ) (0 : Fin 1)).symm (mpullback K J f η.val z)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem inParam_apply (f : V → M) (z v : V) :
    inParam η f z v = η.val (f z) ![mfderiv K J f z v] := by
  change mpullback K J f η.val z (fun _ ↦ v) = _
  rw [mpullback_apply]
  congr 1
  funext i
  fin_cases i
  rfl

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem inParam_smooth (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f z) :
    ContDiffAt ℝ ∞ (inParam η f) z := by
  have h := (η.isSmoothForm.contMDiff (f z)).mpullback_form (contMDiffAt_real hf) (by simp)
  have h' := RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (φ:=mpullback K J f η.val) (s:=univ) h.contMDiffWithinAt
  exact (ofSubsingletonLIE (𝕜:=ℝ) (E:=V) (F:=ℝ) (0 : Fin 1)).symm.contDiff.contDiffAt.comp z
    (h'.contDiffAt univ_mem)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem inParam_alt (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f z) (u v : V) :
    altDeriv (inParam η f) z u v =
    mextDeriv η.val (f z) ![mfderiv K J f z u,mfderiv K J f z v] := by
  have ht := mpullback_mextDeriv_at (φ:=η.val) ((contMDiffAt_real hf).of_le (m:=2) (by simp))
    ((η.isSmoothForm.contMDiff (f z)).of_le (by simp))
  have hb : (fun y ↦ ofSubsingletonLIE (𝕜:=ℝ) (E:=V) (F:=ℝ) (0 : Fin 1) (inParam η f y)) =
      (mpullback K J f η.val : V → V [⋀^Fin 1]→L[ℝ] ℝ) :=
    funext fun _ ↦ LinearIsometryEquiv.apply_symm_apply _ _
  unfold altDeriv
  rw [← extDeriv_ofSubsingletonLIE_apply_pair ((inParam_smooth η hf).differentiableAt (by simp)),
    hb,← mextDeriv_eq_extDeriv,← ht]
  exact mpullback_apply_pair f (mextDeriv η.val) z u v

end ComplexGeometry.SurfaceAnalysis.Primitive
