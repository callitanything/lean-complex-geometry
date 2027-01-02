module

public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Chart
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Compatibility of the defect with a holomorphic parametrization
-/

@[expose] public noncomputable section

open ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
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

variable {f : V → M} {z : V}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ V] in
theorem complex_mfderiv_smul (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f z) (v : V) :
    (mfderiv K J f z (I • v) : E) = (I • · : E → E) (mfderiv K J f z v) := by
  rw [mfderiv_real_apply hf, mfderiv_real_apply hf]
  exact map_smul (mfderiv 𝓘(ℂ,V) 𝓘(ℂ,E) f z) I v

variable {η : SmoothForm 𝓘(ℝ,E) M ℝ 1}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem invariant_inParam (hi : Invariant (E:=E) (mextDeriv η.val (f z)))
    (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f z) :
    InvariantAt (inParam η f) z := by
  intro u v
  rw [inParam_alt η hf, inParam_alt η hf, complex_mfderiv_smul hf, complex_mfderiv_smul hf]
  exact hi _ _

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ V] in
theorem defect_comp {g : M → ℂ} (hg : ContMDiffAt J 𝓘(ℝ,ℂ) ∞ g (f z))
    (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f z) (v : V) :
    defect V (g ∘ f) z v = defect E g (f z) (mfderiv K J f z v) := by
  unfold defect
  rw [mfderiv_comp z (hg.mdifferentiableAt (by simp)) ((contMDiffAt_real hf).mdifferentiableAt (by simp))]
  change (mfderiv J 𝓘(ℝ,ℂ) g (f z) (mfderiv K J f z (I • v)) : ℂ).im -
    (mfderiv J 𝓘(ℝ,ℂ) g (f z) (mfderiv K J f z v) : ℂ).re = _
  rw [complex_mfderiv_smul hf]

end ComplexGeometry.SurfaceAnalysis.Primitive
