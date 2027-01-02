module

import ComplexGeometry.Topology.Connectedness.ConstantLabel
import ComplexGeometry.Analysis.Hypersurface.Prime.PrimeConnected
import ComplexGeometry.Analysis.Hypersurface.Branches.BranchWindow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm
import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSeparation

/-!
# One label on a dense part of a prime germ

Use clopen partitions for all subsets of the label space. Local density
then gives the same label near each point of the entire branch.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

/-- Any label locally constant on the unexcluded part of a prime
hypersurface germ occurs densely there with one and the same value. -/
theorem exists_dense_prime_label {I : Type*} (l : E → I)
    (hf : AnalyticAt ℂ f x) (hp : Prime (ofAnalyticAt f hf))
    (hg : AnalyticAt ℂ g x) (hr : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt g hg))
    (hl : ∀ᶠ y in 𝓝 x, f y = 0 → g y ≠ 0 →
      ∀ᶠ z in 𝓝 y, f z = 0 → g z ≠ 0 → l z = l y) :
    ∃ i : I, ∀ᶠ y in 𝓝 x, f y = 0 →
      ∃ᶠ z in 𝓝 y, f z = 0 ∧ g z ≠ 0 ∧ l z = i := by
  classical
  let S : Set E := {y | f y = 0 ∧ g y ≠ 0}
  have hx : f x = 0 := by
    simpa only [AnalyticGerm.isUnit_iff, eval_ofAnalyticAt, not_not] using hp.not_isUnit
  have hfreq : ∃ᶠ y in 𝓝 x, y ∈ S := frequently_zero_and_ne_zero hf hg hx hr
  let q : Filter E := 𝓝 x ⊓ 𝓟 S
  let : q.NeBot := frequently_iff_neBot.mp hfreq
  have hpart (B : Set I) : (∀ᶠ y in q, l y ∈ B) ∨ (∀ᶠ y in q, l y ∉ B) := by
    let A : Set E := {y | l y ∈ B}
    have hcl : IsClopenOnGerm S A x := by
      filter_upwards [hl] with y hy hyS
      filter_upwards [hy hyS.1 hyS.2] with z hz hzS
      change l z ∈ B ↔ l y ∈ B
      rw [hz hzS.1 hzS.2]
    obtain h | h := hcl.of_prime hf hp hg
    · left
      apply eventually_inf_principal.mpr
      filter_upwards [h] with y hy hyS
      exact hy hyS.1 hyS.2
    · right
      apply eventually_inf_principal.mpr
      filter_upwards [h] with y hy hyS
      exact hy hyS.1 hyS.2
  obtain ⟨i, hi⟩ := exists_eventually_constant_of_partitions (l := q) l hpart
  have he : ∀ᶠ y in 𝓝 x, y ∈ S → l y = i := eventually_inf_principal.mp hi
  refine ⟨i, ?_⟩
  filter_upwards [frequently_ne_zero_along_zeros hf hg hr, eventually_eventually_nhds.mpr he] with y hy hey hy0
  exact ((hy hy0).and_eventually hey).mono (fun z hz ↦ ⟨hz.1.1, hz.1.2, hz.2 hz.1⟩)

end ComplexGeometry
