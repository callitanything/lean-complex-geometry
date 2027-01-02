module

import ComplexGeometry.Analysis.Hypersurface.Prime.PrimeLabel
import ComplexGeometry.Topology.Connectedness.LabelClosure
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm
import ComplexGeometry.Analysis.Hypersurface.Branches.BranchWindow
import Mathlib.Tactic.Positivity.Finset

/-!
# Local equations of closures of labeled regular points
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

variable {J : Type*} [Fintype J] {s : J → E → ℂ} {I : Type*} {R : Set E} {l : E → I}

/-- A locally constant label on a set of regular points assigns one
label to each local prime, even if a global component has several
local branches at the center. -/
theorem exists_branch_labels
    (ha : ∀ i, AnalyticAt ℂ (s i) x)
    (hp : ∀ i, Prime (ofAnalyticAt (s i) (ha i)))
    (hr : Pairwise (fun i j ↦ IsRelPrime (ofAnalyticAt (s i) (ha i))
      (ofAnalyticAt (s j) (ha j))))
    (hl : ∀ᶠ y in 𝓝 x, y ∈ R → ∀ᶠ z in 𝓝 y, z ∈ R → l z = l y)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ R → ∃ j, s j y = 0)
    (ht : ∀ᶠ y in 𝓝 x, ∀ i, s i y = 0 → (∀ j, j ≠ i → s j y ≠ 0) →
      fderiv ℂ (s i) y ≠ 0 → y ∈ R) :
    ∃ b : J → I, ∀ᶠ y in 𝓝 x, ∀ i,
      y ∈ closure {z ∈ R | l z = i} ↔ ∃ j, s j y = 0 ∧ b j = i := by
  classical
  have hlabel (i : J) : ∃ k : I, ∀ᶠ y in 𝓝 x, s i y = 0 →
      ∃ᶠ z in 𝓝 y, z ∈ R ∧ l z = k := by
    obtain ⟨u, hu, hrel, hwin⟩ := exists_simple_branch_window ha hp hr i
    have hloc : ∀ᶠ y in 𝓝 x, s i y = 0 → u y ≠ 0 →
        ∀ᶠ z in 𝓝 y, s i z = 0 → u z ≠ 0 → l z = l y := by
      filter_upwards [hl, ht, hwin, eventually_eventually_nhds.mpr (ht.and hwin)]
        with y hly hty hwy hnear hy0 hyu
      have hyR : y ∈ R := hty i hy0 (hwy hyu).1 (hwy hyu).2
      filter_upwards [hly hyR, hnear] with z hzl ⟨hzt, hzw⟩ hz0 hzu
      exact hzl (hzt i hz0 (hzw hzu).1 (hzw hzu).2)
    obtain ⟨k, hk⟩ := exists_dense_prime_label l (ha i) (hp i) hu hrel hloc
    refine ⟨k, ?_⟩
    filter_upwards [hk, eventually_eventually_nhds.mpr (ht.and hwin)] with y hy hnear hy0
    apply ((hy hy0).and_eventually hnear).mono
    rintro z ⟨⟨hz0, hzu, hzl⟩, hzt, hzw⟩
    exact ⟨hzt i hz0 (hzw hzu).1 (hzw hzu).2, hzl⟩
  choose b hb using hlabel
  have hc : ∀ᶠ y in 𝓝 x, ∀ j, s j y ≠ 0 → ∀ᶠ z in 𝓝 y, s j z ≠ 0 := by
    filter_upwards [eventually_all.mpr (fun j ↦ (ha j).eventually_analyticAt)] with y hy j hne
    exact (hy j).continuousAt.eventually_ne hne
  have hd : ∀ᶠ y in 𝓝 x, ∀ j, s j y = 0 → ∃ᶠ z in 𝓝 y, z ∈ R ∧ l z = b j :=
    eventually_all.mpr hb
  exact ⟨b, eventually_closure_label_iff (A := fun j ↦ {y | s j y = 0}) (b := b) hl hc hs hd⟩

end ComplexGeometry
