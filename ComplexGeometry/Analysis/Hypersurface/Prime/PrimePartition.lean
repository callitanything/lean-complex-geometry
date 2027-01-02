module

import ComplexGeometry.Analysis.Hypersurface.Reduced.GermSupport
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SeveralComplexVariables.AnalyticGerm
import Mathlib.Tactic.Positivity.Finset

/-!
# A prime analytic germ cannot split into two analytic parts

The equations for the pieces need only describe a dense subset away
from the second equation. The zero set of their product is closed and
primality forces one of the individual equations to vanish.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f g : E → ℂ} {S A T : Set E}

/-- A selection whose membership is locally constant along a set
in a neighborhood of a point. -/
def IsClopenOnGerm {X : Type*} [TopologicalSpace X] (S A : Set X) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, y ∈ S → ∀ᶠ z in 𝓝 y, z ∈ S → (z ∈ A ↔ y ∈ A)

theorem IsClopenOnGerm.eventually_or_eventually_not
    (h : IsClopenOnGerm S A x)
    (hf : AnalyticAt ℂ f x) (hp : Prime (ofAnalyticAt f hf)) (hg : AnalyticAt ℂ g x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0 ∧ g y ≠ 0)
    (hd : ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ closure (S ∩ T))
    (ha : ∃ u : E → ℂ, AnalyticAt ℂ u x ∧ ∀ᶠ y in 𝓝 x, y ∈ S ∩ T → (u y = 0 ↔ y ∈ A))
    (hb : ∃ v : E → ℂ, AnalyticAt ℂ v x ∧ ∀ᶠ y in 𝓝 x, y ∈ S ∩ T → (v y = 0 ↔ y ∉ A)) :
    (∀ᶠ y in 𝓝 x, y ∈ S → y ∈ A) ∨ (∀ᶠ y in 𝓝 x, y ∈ S → y ∉ A) := by
  obtain ⟨u, hu, huA⟩ := ha
  obtain ⟨v, hv, hvA⟩ := hb
  let q : E → ℂ := (g * u) * v
  have hq : AnalyticAt ℂ q x := (hg.mul hu).mul hv
  have hqST : ∀ᶠ y in 𝓝 x, y ∈ S ∩ T → q y = 0 := by
    filter_upwards [huA, hvA] with y hyu hyv hy
    by_cases hA : y ∈ A
    · have hu0 := (hyu hy).mpr hA
      simp [q, hu0]
    · have hv0 := (hyv hy).mpr hA
      simp [q, hv0]
  have hqf : ∀ᶠ y in 𝓝 x, f y = 0 → q y = 0 := by
    filter_upwards [he, hd, hqST.eventually_nhds, hq.eventually_continuousAt] with y hy hdy hqnear hcont hfy
    by_cases hgy : g y = 0
    · simp [q, hgy]
    · have hyS : y ∈ S := hy.mpr ⟨hfy, hgy⟩
      let : (𝓝[S ∩ T] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdy hyS)
      have hzero : ∀ᶠ z in 𝓝[S ∩ T] y, q z ∈ ({0} : Set ℂ) := by
        filter_upwards [hqnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzt
        exact hz hzt
      exact isClosed_singleton.mem_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hzero
  have hdiv : ofAnalyticAt f hf ∣ (ofAnalyticAt g hg * ofAnalyticAt u hu) * ofAnalyticAt v hv := by
    have hh := (dvd_germ_iff_eventually_zero hf hq hp).mpr hqf
    change ofAnalyticAt f hf ∣ ofAnalyticAt ((g * u) * v) ((hg.mul hu).mul hv) at hh
    rw [ofAnalyticAt_mul (g * u) v (hg.mul hu) hv, ofAnalyticAt_mul g u hg hu] at hh
    exact hh
  have hprop (P : E → Prop)
      (hlocal : ∀ᶠ y in 𝓝 x, y ∈ S → ∀ᶠ z in 𝓝 y, z ∈ S → (P z ↔ P y))
      (hPT : ∀ᶠ z in 𝓝 x, z ∈ S ∩ T → P z) : ∀ᶠ y in 𝓝 x, y ∈ S → P y := by
    filter_upwards [hlocal, hd, hPT.eventually_nhds] with y hy hdy hnear hyS
    let : (𝓝[S ∩ T] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdy hyS)
    have hex : ∀ᶠ z in 𝓝[S ∩ T] y, P y := by
      filter_upwards [(hy hyS).filter_mono nhdsWithin_le_nhds,
        hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzt hmem
      exact (hz hmem.1).mp (hzt hmem)
    exact hex.exists.choose_spec
  rcases hp.dvd_mul.mp hdiv with hgu | hvdiv
  · rcases hp.dvd_mul.mp hgu with hgdiv | hudiv
    · left
      have hgz := (dvd_germ_iff_eventually_zero hf hg hp).mp hgdiv
      filter_upwards [he, hgz] with y hy hy0 hyS
      exact False.elim ((hy.mp hyS).2 (hy0 (hy.mp hyS).1))
    · left
      have huz := (dvd_germ_iff_eventually_zero hf hu hp).mp hudiv
      apply hprop (fun y ↦ y ∈ A) h
      filter_upwards [he, huA, huz] with y hy hyu hy0 hyST
      exact (hyu hyST).mp (hy0 (hy.mp hyST.1).1)
  · right
    have hvz := (dvd_germ_iff_eventually_zero hf hv hp).mp hvdiv
    refine hprop (fun y ↦ y ∉ A) ?_ ?_
    · filter_upwards [h] with y hy hyS
      filter_upwards [hy hyS] with z hz hzS
      exact (hz hzS).not
    · filter_upwards [he, hvA, hvz] with y hy hyv hy0 hyST
      exact (hyv hyST).mp (hy0 (hy.mp hyST.1).1)

end ComplexGeometry
