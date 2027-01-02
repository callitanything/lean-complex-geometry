module

public import ComplexGeometry.Analysis.Hypersurface.Branches.BranchWindow
public import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSupport
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm
import Mathlib.Tactic.Positivity.Finset
import SeveralComplexVariables.AnalyticGerm.CoordinateChange

/-!
# A local alternative on a prime hypersurface

If the germ is not contained in a closed analytic subset, its points
outside that subset are dense along the germ on a neighborhood.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ}

theorem prime_germ_alternative {J : Type*} [Finite J] {A : Set E} {u : J → E → ℂ}
    (hf : AnalyticAt ℂ f x) (hp : Prime (ofAnalyticAt f hf))
    (hu : ∀ i, AnalyticAt ℂ (u i) x) (he : ∀ᶠ y in 𝓝 x, y ∈ A ↔ ∀ i, u i y = 0) :
    (∀ᶠ y in 𝓝 x, f y = 0 → y ∈ A) ∨
    (∀ᶠ y in 𝓝 x, f y = 0 → ∃ᶠ z in 𝓝 y, f z = 0 ∧ z ∉ A) := by
  classical
  by_cases hdiv : ∀ i, ofAnalyticAt f hf ∣ ofAnalyticAt (u i) (hu i)
  · left
    have hz : ∀ᶠ y in 𝓝 x, ∀ i, f y = 0 → u i y = 0 := by
      apply eventually_all.mpr
      intro i
      exact (dvd_germ_iff_eventually_zero hf (hu i) hp).mp (hdiv i)
    filter_upwards [he, hz] with y hy hyu hfy
    exact hy.mpr (fun i ↦ hyu i hfy)
  · right
    push Not at hdiv
    obtain ⟨i, hi⟩ := hdiv
    have hrel : IsRelPrime (ofAnalyticAt f hf) (ofAnalyticAt (u i) (hu i)) :=
      hp.irreducible.isRelPrime_iff_not_dvd.mpr hi
    have hfreq := frequently_ne_zero_along_zeros hf (hu i) hrel
    filter_upwards [hfreq, he.eventually_nhds] with y hy hnear hfy
    apply ((hy hfy).and_eventually hnear).mono
    rintro z ⟨⟨hzf, hzu⟩, hzA⟩
    refine ⟨hzf, ?_⟩
    intro hz
    exact hzu ((hzA.mp hz) i)

end ComplexGeometry
