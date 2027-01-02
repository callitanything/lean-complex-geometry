module

import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic
public import TauCeti.Geometry.Manifold.DeRham.Basic
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
public import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Chart
public import ComplexGeometry.Surface.Period.Pointwise.Trace
public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
import ComplexGeometry.Manifold.DifferentialForm.ComplexPrimitive.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Returning a primitive from a chart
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

variable {η : SmoothForm 𝓘(ℝ,E) M ℝ 1}
omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem inParam_inv {f : V → M} {g : M → V} {x : M}
    (hf : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,E) ∞ f (g x))
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,V) ∞ g x)
    (hi : f ∘ g =ᶠ[𝓝 x] id) (v : E) :
    inParam η f (g x) (mfderiv J K g x v) = η.val x ![v] := by
  calc
    _ = mpullback J K g (mpullback K J f η.val) x ![v] := by
      rw [mpullback_apply]
      change mpullback K J f η.val (g x) (fun _ ↦ mfderiv J K g x v) = _
      congr 1
      funext i
      fin_cases i
      rfl
    _ = _ := by
      rw [← mpullback_comp_at ((contMDiffAt_real hg).mdifferentiableAt (by simp))
        ((contMDiffAt_real hf).mdifferentiableAt (by simp)), hi.mpullback_eq, mpullback_id]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "C" => 𝓘(ℂ,ι → ℂ)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [DecidableEq ι] in
theorem defect_comp_map {z : M} {f : M → ι → ℂ} {g : (ι → ℂ) → ℂ} (hg : ContMDiffAt 𝓘(ℝ,ι → ℂ) 𝓘(ℝ,ℂ) ∞ g (f z))
    (hf : ContMDiffAt 𝓘(ℂ,E) C ∞ f z) (v : E) :
    defect E (g ∘ f) z v = defect (ι → ℂ) g (f z) (mfderiv J 𝓘(ℝ,ι → ℂ) f z v) := by
  unfold defect
  rw [mfderiv_comp z (hg.mdifferentiableAt (by simp)) ((contMDiffAt_real hf).mdifferentiableAt (by simp))]
  change (mfderiv 𝓘(ℝ,ι → ℂ) 𝓘(ℝ,ℂ) g (f z) (mfderiv J 𝓘(ℝ,ι → ℂ) f z (I • v)) : ℂ).im -
    (mfderiv 𝓘(ℝ,ι → ℂ) 𝓘(ℝ,ℂ) g (f z) (mfderiv J 𝓘(ℝ,ι → ℂ) f z v) : ℂ).re = _
  have hn : (mfderiv J 𝓘(ℝ,ι → ℂ) f z (I • v) : ι → ℂ) =
      (I • · : (ι → ℂ) → (ι → ℂ)) (mfderiv J 𝓘(ℝ,ι → ℂ) f z v) := by
    rw [mfderiv_real_apply hf, mfderiv_real_apply hf]
    exact map_smul (mfderiv 𝓘(ℂ,E) C f z) I v
  rw [hn]

omit [FiniteDimensional ℂ E] in
theorem of_param (hi : ∀ x, Invariant (E:=E) (mextDeriv η.val x)) (x : M)
    {f : (ι → ℂ) → M} {g : M → ι → ℂ}
    (hf : ∀ᶠ z in 𝓝 (g x), ContMDiffAt C 𝓘(ℂ,E) ∞ f z)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) C ∞ g y)
    (he : f ∘ g =ᶠ[𝓝 x] id) :
    ∃ u : M → ℂ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt J 𝓘(ℝ,ℂ) ∞ u y ∧ ∀ v : E, defect E u y v = -(η.val y ![v]) := by
  obtain ⟨u, hu⟩ := solve_model (a:=inParam η f) (z:=g x)
    (hf.mono fun z dz ↦ ⟨inParam_smooth η dz,invariant_inParam (hi _) dz⟩)
  refine ⟨u ∘ g, ?_⟩
  have hc := hg.self_of_nhds.continuousAt
  filter_upwards [hg, hc.eventually hf, hc.eventually hu, eventually_eventually_nhds.mpr he] with y hy hz ho he'
  have hd := contMDiffAt_iff_contDiffAt.mpr ho.1
  refine ⟨hd.comp y (contMDiffAt_real hy), ?_⟩
  intro v
  rw [defect_comp_map hd hy,ho.2,inParam_inv hz hy he']

end ComplexGeometry.SurfaceAnalysis.Primitive
