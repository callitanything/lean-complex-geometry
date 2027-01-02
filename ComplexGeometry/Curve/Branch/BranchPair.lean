module

import ComplexGeometry.Curve.Branch.BranchDirections
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
public import ComplexGeometry.Curve.Normalization.Defect.EqualValues
public import ComplexGeometry.Manifold.Chart.ChartDifferential
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Branch.BranchCoordinate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.RingTheory.PicardGroup

/-!
# Independent local parameters on two branches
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
  {b c : B} {f g : X → ℂ}

variable (x b c f) in
/-- A function on the surface that is the centered coordinate on the first
branch and zero on the second. -/
def IsBranchCoordinate (_hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) : Prop :=
  i b = x ∧ i c = x ∧ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧ f x = 0 ∧
    f ∘ i =ᶠ[𝓝 b] curveParameter b ∧ f ∘ i =ᶠ[𝓝 c] fun _ ↦ 0

theorem holomorphicGerms.ExtendsEqualValues.exists_branch_coordinate
    (h : ExtendsEqualValues hi x) (hb : i b = x) (hc : i c = x) (hne : b ≠ c) :
    ∃ f, IsBranchCoordinate x b c f hi := by
  obtain ⟨f,hf,hz,hb',hc'⟩ := h.exists_coordinate hi b hb
  exact ⟨f,hb,hc,hf,hz,hb',hc' c hc hne.symm⟩

namespace IsBranchCoordinate

variable (hf : IsBranchCoordinate x b c f hi) (hg : IsBranchCoordinate x c b g hi)

include hf

theorem along (v : ℂ) :
    modelDifferential E ℂ f x (modelDifferential ℂ E i b v) = v :=
  (modelDifferential_on_branch hi hf.2.2.1 hf.1 hf.2.2.2.2.1 v).trans
    (modelDifferential_curveParameter b v)

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem across (v : ℂ) :
    modelDifferential E ℂ f x (modelDifferential ℂ E i c v) = 0 := by
  refine (modelDifferential_on_branch hi hf.2.2.1 hf.2.1 hf.2.2.2.2.2 v).trans ?_
  change mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun _ : B ↦ (0 : ℂ)) c v = 0
  rw [mfderiv_const]
  rfl

include hg

private theorem surjective_pair : Surjective ((modelDifferential E ℂ f x).prod
    (modelDifferential E ℂ g x)) := by
  rintro ⟨u,v⟩
  refine ⟨modelDifferential ℂ E i b u + modelDifferential ℂ E i c v,?_⟩
  simp only [LinearMap.prod_apply,Function.prod,map_add,hf.along hi,hf.across hi,hg.along hi,hg.across hi]
  exact Prod.ext (add_zero u) (zero_add v)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] (d : finrank ℂ E = 2)

include d in
theorem localDiffeomorph :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun y ↦ (f y,g y)) x := by
  let e := (LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (by simp [d,finrank_prod])).toContinuousLinearEquiv
  apply isLocalDiffeomorphAt_of_injective_pair e hf.2.2.1 hg.2.2.1
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.toLinearEquiv.finrank_eq).mpr
  exact hf.surjective_pair hi hg

end IsBranchCoordinate

end ComplexGeometry
