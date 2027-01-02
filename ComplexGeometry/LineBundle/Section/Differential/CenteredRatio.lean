module

import ComplexGeometry.LineBundle.Section.Differential.BracketRatio
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# Differentials of centered ratios and linear combinations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}

theorem sectionDifferential_sub_smul (t s : H.sections) (a : ℂ) (x : M) (v : E) :
    sectionDifferential (t - a • s) x v =
      sectionDifferential t x v - a * sectionDifferential s x v := by
  let i := H.indexAt x
  let A := fun _ : M ↦ a
  have he : H.coeff (t - a • s : H.sections).val i =
      H.coeff t.val i - A * H.coeff s.val i := by
    funext y
    change H.factor (H.indexAt y) i y * (t.val y - a * s.val y) =
      H.factor (H.indexAt y) i y * t.val y - a * (H.factor (H.indexAt y) i y * s.val y)
    ring
  have ha : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x := contMDiffAt_const
  have hs := H.mem_sections_iff_at_index.mp s.property x
  have ht := H.mem_sections_iff_at_index.mp t.property x
  have hd := ((ht.mdifferentiableAt (by simp)).hasMFDerivAt.sub
    ((ha.mul hs).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hz : modelDifferential E ℂ A x v = 0 :=
    DFunLike.congr_fun (hasMFDerivAt_const (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)) a x).mfderiv v
  change modelDifferential E ℂ (H.coeff _ i) x v = _
  rw [he]
  have hv : modelDifferential E ℂ (H.coeff t.val i - A * H.coeff s.val i) x v =
      sectionDifferential t x v - modelDifferential E ℂ (A * H.coeff s.val i) x v :=
    congrArg (fun F : TangentSpace 𝓘(ℂ,E) x →L[ℂ] ℂ ↦ F v) hd
  rw [hv,modelDifferential_mul ha hs,hz,mul_zero,add_zero]
  rfl

theorem sectionDifferential_centered_ratio (t s : H.sections) {x : M}
    (hs : s.val x ≠ 0) (v : E) :
    sectionDifferential (t - (t.val x / s.val x) • s) x v =
      s.val x * modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x v := by
  have hb := sectionBracket_ratio s t hs v
  change s.val x * sectionDifferential t x v - t.val x * sectionDifferential s x v =
    s.val x ^ 2 * modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x v at hb
  rw [sectionDifferential_sub_smul]
  field_simp
  linear_combination hb

end ComplexGeometry.LineCocycle
