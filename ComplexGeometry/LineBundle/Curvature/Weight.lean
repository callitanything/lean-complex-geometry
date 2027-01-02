module

import ComplexGeometry.Manifold.OneForm.Integral.SmoothPeriodCorrection
public import ComplexGeometry.LineBundle.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ComplexGeometry.LineBundle.Curvature.Logarithm
import ComplexGeometry.Manifold.OneForm.Integral.RealRestriction
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Geometry.Manifold.Complex.Orientation

/-!
# A system of smooth weights with the prescribed transition law
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

variable {x : M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem log_norm_smooth {g : M → ℂ} (h : ∀ᶠ y in 𝓝 x, ContMDiffAt R D ∞ g y) (hne : g x ≠ 0) :
    ContMDiffAt R 𝓘(ℝ) ∞ (fun y ↦ Real.log ‖g y‖) x := by
  obtain ⟨z,hz⟩ := branch h hne
  apply (reCLM.contMDiffAt.comp x hz.self_of_nhds.1).congr_of_eventuallyEq
  filter_upwards [hz] with y hy
  rw [←hy.2,Complex.norm_exp,Real.log_exp]
  rfl

variable {ι : Type*} (L : LineCocycle E M ι)

/-- A smooth Hermitian metric on a holomorphic line bundle, given by local weights. In the frame of the
domain `i` the norm of a vector with coefficient `c` at `x` is `exp (u i x) * ‖c‖`. The differences of
the weights are the logarithms of the norms of the transition functions, so these norms agree on
overlaps. The curvature form is `Weight.form`, with local formula `Weight.form_apply`. A weight exists
on every compact Hausdorff manifold, by `weight_exists`. -/
structure Weight where
  /-- The real weight on each domain of the line cocycle. -/
  u : ι → M → ℝ
  smooth : ∀ i x, x ∈ L.domain i → ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ) ∞ (u i) x
  glue : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
    u i x = u j x + Real.log ‖L.factor i j x‖

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem factor_smooth {i j : ι} (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
    ContMDiffAt C J ∞ (L.factor i j) x :=
  (L.regular i j x ⟨hi,hj⟩).contMDiffAt
    (((L.domain i).isOpen.inter (L.domain j).isOpen).mem_nhds ⟨hi,hj⟩)

/-- Every line cocycle on a compact Hausdorff complex manifold admits smooth weights. -/
theorem weight_exists [CompactSpace M] [T2Space M] : Nonempty (Weight L) := by
  let v : ι → M → ℝ := fun i y ↦ Real.log ‖L.factor i (L.indexAt y) y‖
  have hr (i j : ι) (x : M) (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
      v i x = v j x + Real.log ‖L.factor i j x‖ := by
    unfold v
    rw [L.comp i j _ x hi hj (L.mem_domain x),norm_mul,Real.log_mul
      (norm_ne_zero_iff.mpr (L.factor_ne_zero hj (L.mem_domain x)))
      (norm_ne_zero_iff.mpr (L.factor_ne_zero hi hj))]
  have hs (i j : ι) (x : M) (hi : x ∈ L.domain i) (hj : x ∈ L.domain j) :
      ContMDiffAt R 𝓘(ℝ) ∞ (v i - v j) x := by
    have he := (L.domain i).isOpen.eventually_mem hi |>.and ((L.domain j).isOpen.eventually_mem hj)
    have hn := log_norm_smooth (he.mono fun y hy ↦ contMDiffAt_real
      (factor_smooth L hy.1 hy.2)) (L.factor_ne_zero hi hj)
    apply hn.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [Pi.sub_apply,hr i j y hy.1 hy.2,add_sub_cancel_left]
  obtain ⟨b,hb⟩ := ComplexGeometry.exists_smooth_correction (s:=fun i ↦ L.domain i)
    (fun i ↦ (L.domain i).isOpen) (fun x ↦ ⟨_,L.mem_domain x⟩) v hs
  refine ⟨⟨fun i ↦ v i - b,hb,?_⟩⟩
  intro i j x hi hj
  simp only [Pi.sub_apply,hr i j x hi hj]
  abel

end ComplexGeometry.SurfaceAnalysis.Curvature
