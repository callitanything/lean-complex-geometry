module

import ComplexGeometry.Analysis.Hypersurface.Prime.PrimeDisc
import ComplexGeometry.Analysis.Hypersurface.Reduced.LocalGermEquiv
import ComplexGeometry.Analysis.Coordinate.RegularAxis
public import ComplexGeometry.Analysis.Hypersurface.Prime.PrimePartition

/-!
# Locally constant selections on a prime hypersurface germ

An affine change of coordinates produces a regular vertical direction
and preserves primality. The omitted zero set may contain the center.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ} {S A T : Set E}

theorem IsClopenOnGerm.preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} {s t : Set Y} {a : X} {b : Y}
    (h : IsClopenOnGerm s t b) (hφ : ∀ᶠ y in 𝓝 a, ContinuousAt φ y) (he : φ a = b) :
    IsClopenOnGerm (φ ⁻¹' s) (φ ⁻¹' t) a := by
  have ht : Tendsto φ (𝓝 a) (𝓝 b) := by
    rw [← he]
    exact hφ.self_of_nhds.tendsto
  filter_upwards [ht.eventually h, hφ] with y hy hyc hys
  exact hyc.tendsto.eventually (hy hys)

/-- A relatively clopen selection on a punctured prime hypersurface germ
is either full or empty near the center. -/
theorem IsClopenOnGerm.of_prime
    (hs : IsClopenOnGerm {y | f y = 0 ∧ g y ≠ 0} A x)
    (hf : AnalyticAt ℂ f x) (hp : Prime (ofAnalyticAt f hf))
    (hg : AnalyticAt ℂ g x) :
    (∀ᶠ y in 𝓝 x, f y = 0 → g y ≠ 0 → y ∈ A) ∨
    (∀ᶠ y in 𝓝 x, f y = 0 → g y ≠ 0 → y ∉ A) := by
  classical
  by_cases h0 : f x = 0
  · obtain ⟨P, e, d, hd⟩ := exists_regular_axis hf h0 hp.ne_zero
    let φ : P × ℂ → E := fun z ↦ x + e z
    let ψ : E → P × ℂ := fun y ↦ e.symm (y - x)
    have hφ : AnalyticAt ℂ φ 0 := analyticAt_const.add (e.analyticAt 0)
    have hφ0 : φ 0 = x := by simp [φ]
    have hψ : AnalyticAt ℂ ψ x := by
      apply (e.symm.analyticAt (x - x)).comp_of_eq (analyticAt_id.sub analyticAt_const)
      rfl
    have hl : ∀ᶠ z in 𝓝 0, ψ (φ z) = z := by
      filter_upwards with z
      simp [φ, ψ]
    have hr : ∀ᶠ y in 𝓝 x, φ (ψ y) = y := by
      filter_upwards with y
      simp [φ, ψ]
    obtain ⟨q, hq⟩ := exists_localGermEquiv hφ hψ hφ0 hl hr
    have hfφ : AnalyticAt ℂ (f ∘ φ) 0 := hf.comp_of_eq hφ hφ0
    have hgφ : AnalyticAt ℂ (g ∘ φ) 0 := hg.comp_of_eq hφ hφ0
    have hpφ : Prime (ofAnalyticAt (f ∘ φ) hfφ) := by
      have hh : Prime (q (ofAnalyticAt f hf)) := (MulEquiv.prime_iff q).mpr hp
      simpa only [hq] using hh
    have hsφ : IsClopenOnGerm {z : P × ℂ | (f ∘ φ) z = 0 ∧ (g ∘ φ) z ≠ 0}
        (φ ⁻¹' A) 0 := by
      apply hs.preimage _ hφ0
      exact Filter.Eventually.of_forall (fun z ↦ (continuous_const.add e.continuous).continuousAt)
    have ht : analyticOrderAt (fun z : ℂ ↦ (f ∘ φ) (0, z)) 0 ≠ ⊤ := by
      have he : analyticOrderAt (fun z : ℂ ↦ (f ∘ φ) (0, z)) 0 = d := by
        simpa [φ, Function.comp_def] using hd
      rw [he]
      exact ENat.natCast_ne_top d
    have hresult := hsφ.of_finite_order hfφ hpφ hgφ ht
    have hψt : Tendsto ψ (𝓝 x) (𝓝 (0 : P × ℂ)) := by
      have he : ψ x = 0 := by simp [ψ]
      simpa only [he] using hψ.continuousAt.tendsto
    rcases hresult with hfull | hempty
    · left
      filter_upwards [hψt.eventually hfull, hr] with y hy hyid hyf hyg
      have hv := hy (by simpa only [Function.comp_apply, hyid] using hyf)
        (by simpa only [Function.comp_apply, hyid] using hyg)
      simpa only [Set.mem_preimage, hyid] using hv
    · right
      filter_upwards [hψt.eventually hempty, hr] with y hy hyid hyf hyg
      have hv := hy (by simpa only [Function.comp_apply, hyid] using hyf)
        (by simpa only [Function.comp_apply, hyid] using hyg)
      simpa only [Set.mem_preimage, hyid] using hv
  · right
    filter_upwards [hf.continuousAt.eventually_ne h0] with y hy hyf _
    exact (hy hyf).elim

end ComplexGeometry
