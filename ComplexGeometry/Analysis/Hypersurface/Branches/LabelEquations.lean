module

import ComplexGeometry.Analysis.Hypersurface.Branches.BranchLabels
import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedSubproduct
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm
import Mathlib.Tactic.Positivity.Finset

/-!
# Reduced local equations for closures of labeled regular loci
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

variable {I : Type*} {R : Set E} {l : E → I}

/-- Closures of sets of regular points with a fixed label have simultaneous
reduced equations. Only finitely many closures meet a small neighborhood. -/
theorem exists_local_label_equations (hf : AnalyticAt ℂ f x) (hn : ¬ f =ᶠ[𝓝 x] 0)
    (hl : ∀ᶠ y in 𝓝 x, y ∈ R → ∀ᶠ z in 𝓝 y, z ∈ R → l z = l y)
    (hs : ∀ᶠ y in 𝓝 x, y ∈ R → f y = 0)
    (ht : ∀ᶠ y in 𝓝 x, ∀ g : E → ℂ, AnalyticAt ℂ g y → g y = 0 →
      fderiv ℂ g y ≠ 0 → (∀ᶠ z in 𝓝 y, f z = 0 ↔ g z = 0) → y ∈ R) :
    ∃ (u : I → E → ℂ) (B : Set I), B.Finite ∧
      ∀ᶠ y in 𝓝 x, (f y = 0 ↔ ∃ i, u i y = 0) ∧
        ∀ i, (u i y = 0 ↔ y ∈ closure {z ∈ R | l z = i}) ∧ (u i y = 0 → i ∈ B) ∧
          ∃ h : AnalyticAt ℂ (u i) y, Squarefree (ofAnalyticAt (u i) h) := by
  classical
  have htriv : ∀ᶠ y in 𝓝 x, f y = 0 → f y = 0 := Eventually.of_forall (fun _ h ↦ h)
  obtain ⟨n, s, m, a, h, hp, hnear⟩ := exists_reducedEquationsAt hf hf hn htriv
  have hR : ∀ᶠ y in 𝓝 x, y ∈ R → ∃ j, s j y = 0 := by
    filter_upwards [hs, hnear] with y hy hred hyR
    exact hred.zero_iff.mp (hy hyR)
  have htest : ∀ᶠ y in 𝓝 x, ∀ i, s i y = 0 → (∀ j, j ≠ i → s j y ≠ 0) →
      fderiv ℂ (s i) y ≠ 0 → y ∈ R := by
    filter_upwards [ht, hnear, eventually_eventually_nhds.mpr hnear] with y hy hred hrednear i hi hother hder
    apply hy (s i) (hred.equations i) hi hder
    have hothernear : ∀ᶠ z in 𝓝 y, ∀ j, j ≠ i → s j z ≠ 0 := by
      apply eventually_all.mpr
      intro j
      by_cases hji : j = i
      · exact Eventually.of_forall (fun _ hj ↦ (hj hji).elim)
      · filter_upwards [(hred.equations j).continuousAt.eventually_ne (hother j hji)] with z hz _
        exact hz
    filter_upwards [hrednear, hothernear] with z hz hzother
    rw [hz.zero_iff]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · simpa [hji] using hj
      · exact (hzother j hji hj).elim
    · exact fun hz ↦ ⟨i, hz⟩
  obtain ⟨b, hb⟩ := exists_branch_labels h.equations hp h.factors.separate hl hR htest
  have hu (i : I) := exists_reduced_subproduct s (fun j ↦ b j = i)
  choose u huZero huSquare using hu
  let B : Set I := Set.range b
  have hB : B.Finite := Set.finite_range b
  refine ⟨u, B, hB, ?_⟩
  filter_upwards [hnear, hb] with y hy hlabels
  constructor
  · rw [hy.zero_iff]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨b j, (huZero (b j) y).mpr ⟨j, hj, rfl⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj, hji⟩ := (huZero i y).mp hi
      exact ⟨j, hj⟩
  · intro i
    refine ⟨?_, ?_, huSquare i hy⟩
    · rw [huZero i y, hlabels i]
    · intro hi
      obtain ⟨j, hj, hji⟩ := (huZero i y).mp hi
      exact ⟨j, hji⟩

end ComplexGeometry
