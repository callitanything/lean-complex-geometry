module

public import ComplexGeometry.Surface.Period.Potential.CauchyRiemann
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Real linearity of the defect
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter Function Set
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology ContDiff Manifold
open ComplexGeometry

namespace ComplexGeometry.SurfaceAnalysis
namespace Potentials

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {ι : Type} {U : ι → Opens M}

set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
local notation "J" => 𝓘(ℝ, E)
local notation "C" => 𝓘(ℝ, ℂ)

theorem defect_linear (a b : ℝ) {f g : M → ℂ} {x : M}
    (hf : ContMDiffAt J C ∞ f x) (hg : ContMDiffAt J C ∞ g x) :
    defect E (a • f + b • g) x = a • defect E f x + b • defect E g x := by
  have he (t : ℝ) {k : M → ℂ} (hk : ContMDiffAt J C ∞ k x) (v : E) :
      (id (α := ℂ) (mfderiv J C (t • k) x v)) = t • (id (α := ℂ) (mfderiv J C k x v)) := by
    let m : ℂ →L[ℝ] ℂ := t • ContinuousLinearMap.id ℝ ℂ
    change (mfderiv J C (m ∘ k) x v : ℂ) = _
    rw [mfderiv_comp x (m.contMDiff (n := ∞) _ |>.mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp)),mfderiv_eq_fderiv,m.fderiv]
    rfl
  have ha : ContMDiffAt J C ∞ (a • f) x :=
    (a • ContinuousLinearMap.id ℝ ℂ).contMDiff.contMDiffAt.comp x hf
  have hb : ContMDiffAt J C ∞ (b • g) x :=
    (b • ContinuousLinearMap.id ℝ ℂ).contMDiff.contMDiffAt.comp x hg
  have hs (w : E) :
      (mfderiv J C (a • f + b • g) x w : ℂ) =
        a • (id (α := ℂ) (mfderiv J C f x w)) + b • (id (α := ℂ) (mfderiv J C g x w)) := by
    rw [mfderiv_add (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))]
    exact congrArg₂ (fun u v : ℂ ↦ u + v) (he a hf w) (he b hg w)
  funext v
  have him := congrArg Complex.im (hs (Complex.I • v))
  have hre := congrArg Complex.re (hs v)
  unfold defect
  rw [him,hre]
  simp only [id_eq,Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.add_re,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

abbrev derivReal (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Type}
    [TopologicalSpace M] [ChartedSpace E M] (r : M → ℝ) (x : M) : E →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ) r x

def pair (r s : M → ℝ) : M → ℂ := fun x ↦ Complex.equivRealProdCLM.symm (r x,s x)

theorem smooth_pair {x : M} {r s : M → ℝ} (hr : ContMDiffAt J 𝓘(ℝ) ∞ r x)
    (hs : ContMDiffAt J 𝓘(ℝ) ∞ s x) : ContMDiffAt J C ∞ (pair r s) x :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
    (hr.prodMk_space hs)

theorem defect_pair {x : M} {r s : M → ℝ} (hr : ContMDiffAt J 𝓘(ℝ) ∞ r x)
    (hs : ContMDiffAt J 𝓘(ℝ) ∞ s x) (v : E) :
    defect E (pair r s) x v =
      (derivReal E s x (Complex.I • v) : ℝ) - (derivReal E r x v : ℝ) := by
  have hh (l : ℂ →L[ℝ] ℝ) (w : E) :
      (derivReal E (l ∘ pair r s) x w : ℝ) =
      l (mfderiv J C (pair r s) x w) := by
    unfold derivReal
    rw [mfderiv_comp x (l.contMDiff (n := ∞) _ |>.mdifferentiableAt (by simp))
      ((smooth_pair hr hs).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,l.fderiv]
    rfl
  exact congrArg₂ (fun u v : ℝ ↦ u - v) (hh Complex.imCLM (Complex.I • v)).symm (hh Complex.reCLM v).symm

end Potentials
end ComplexGeometry.SurfaceAnalysis
