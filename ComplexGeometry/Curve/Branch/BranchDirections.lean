module

import ComplexGeometry.Curve.Branch.BranchCoordinate
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Independent tangent directions on branches with equal-value extension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) {x : X}

omit [IsManifold 𝓘(ℂ) ∞ B] in
include hi in
theorem modelDifferential_on_branch {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    {b : B} (hb : i b = x) {g : B → ℂ} (he : f ∘ i =ᶠ[𝓝 b] g) (v : ℂ) :
    modelDifferential E ℂ f x (modelDifferential ℂ E i b v) =
      modelDifferential ℂ ℂ g b v := by
  subst hb
  have hh := he.mfderiv_eq (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
  rw [mfderiv_comp b (hf.mdifferentiableAt (by simp))
    ((hi b).mdifferentiableAt (by simp))] at hh
  exact DFunLike.congr_fun hh v

namespace holomorphicGerms

variable (h : ExtendsEqualValues hi x)
include h

theorem ExtendsEqualValues.injective_branch {b : B} (hb : i b = x) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b) := by
  obtain ⟨f,hf,_,hg,_⟩ := h.exists_coordinate hi b hb
  have he (v : ℂ) : modelDifferential E ℂ f x (modelDifferential ℂ E i b v) = v :=
    (modelDifferential_on_branch hi hf hb hg v).trans (modelDifferential_curveParameter b v)
  exact (show LeftInverse (modelDifferential E ℂ f x) (modelDifferential ℂ E i b)
    from he).injective

theorem ExtendsEqualValues.linearIndependent :
    LinearIndependent ℂ (fun b : ↥(i ⁻¹' {x}) ↦ modelDifferential ℂ E i b.val 1) := by
  classical
  rw [linearIndependent_iff']
  intro t w hw b hb
  obtain ⟨f,hf,_,hg,hf'⟩ := h.exists_coordinate hi b.val b.property
  let u := modelDifferential E ℂ f x
  have hx := congrArg u hw
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem b hb] at hx
  · have h1 : u (modelDifferential ℂ E i b.val 1) = 1 :=
      (modelDifferential_on_branch hi hf b.property hg 1).trans
        (modelDifferential_curveParameter b.val 1)
    simpa only [map_smul,h1,smul_eq_mul,mul_one] using hx
  · intro a _ ha
    have ha' := hf' a.val a.property (fun h ↦ ha (Subtype.ext h))
    have h0 : u (modelDifferential ℂ E i a.val 1) = 0 := by
      refine (modelDifferential_on_branch hi hf a.property ha' 1).trans ?_
      change mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun _ : B ↦ (0 : ℂ)) a.val (1 : ℂ) = 0
      rw [mfderiv_const]
      rfl
    rw [map_smul,h0,smul_zero]

theorem ExtendsEqualValues.card_le [FiniteDimensional ℂ E] :
    Nat.card ↥(i ⁻¹' {x}) ≤ finrank ℂ E := by
  classical
  have hl := h.linearIndependent hi
  let := hl.finite
  let := Fintype.ofFinite ↥(i ⁻¹' {x})
  rw [Nat.card_eq_fintype_card]
  exact hl.fintype_card_le_finrank

end holomorphicGerms

end ComplexGeometry
