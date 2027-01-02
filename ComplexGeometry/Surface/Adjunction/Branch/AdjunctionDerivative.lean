module

import ComplexGeometry.Surface.Adjunction.Branch.AdjunctionEquation
public import ComplexGeometry.Curve.Branch.BranchPair
public import ComplexGeometry.Surface.Adjunction.Branch.BranchAdjunction
import ComplexGeometry.Curve.Branch.BranchCoordinate
import ComplexGeometry.Manifold.Chart.ChartArea
import ComplexGeometry.Manifold.Product.ProductDifferential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Derivative of the adjunction multiplier at a double point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] {i : B → X}

namespace LineCocycle

variable {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (e : Basis (Fin 2) ℂ E) (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
  (hinj : ∀ b, Injective (modelDifferential ℂ E i b)) (hz : ∀ b, s.val (i b) = 0)

variable [FiniteDimensional ℂ E] {b c : B} {f g u : X → ℂ}
  (hf : IsBranchCoordinate (i b) b c f hi)
  (hg : IsBranchCoordinate (i b) c b g hi)
  (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u (i b))
  (he : f * g =ᶠ[𝓝 (i b)] L.coeff s.val (L.indexAt (i b)) * u)

include hf hg hu he in
/-- First differentiate the equation across the branch, then along it. -/
theorem branchAdjunction_derivative
    (hw : (branchAdjunction s e hi hinj hz).val b = 0) :
    (u (i b) * planeArea e (modelDifferential ℂ E i b 1) (modelDifferential ℂ E i c 1)) *
      sectionDifferential (branchAdjunction s e hi hinj hz) b 1 = 1 := by
  let A := (canonicalLine ℂ B).homLine (((canonicalLine E X).tensor L).pullback hi)
  let w := branchAdjunction s e hi hinj hz
  let v : E := modelDifferential ℂ E i c 1
  have h := branchAdjunction_equation s e hi hinj hz hf.2.2.1 hg.2.2.1 hu he
    hf.2.2.2.2.1 hg.2.2.2.2.2 v
  dsimp only at h
  rw [mul_comm (curveParameter b)] at h
  have hG := (contMDiffAt_chartDifferential hg.2.2.1 v).comp b (hi b)
  have hW := A.mem_sections_iff_at_index.mp w.property b
  have hD := (hu.comp b (hi b)).mul
    (contMDiffAt_planeArea e (contMDiffAt_chartDifferential (hi b) 1) v)
  have hz' : A.coeff w.val (A.indexAt b) b = 0 := (A.coeff_indexAt w.val b).trans hw
  have h₁ := modelDifferential_of_eq_products hG (contMDiffAt_curveParameter b) hW hD
    h (curveParameter_self b) hz' 1
  rw [modelDifferential_curveParameter,mul_one] at h₁
  simp only [Pi.mul_apply,comp_apply,chartDifferential_at_center] at h₁
  exact h₁.symm.trans (hg.along hi 1)

end LineCocycle

end ComplexGeometry
