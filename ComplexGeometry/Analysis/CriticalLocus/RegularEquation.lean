module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Constructions

/-!
# A regular equation on part of a critical locus

Choose the least positive order of a nonvanishing derivative anywhere
on the given set. Differentiation one fewer time gives a scalar equation
that contains the set and is regular at one of its points.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- A nonconstant analytic germ has a nonzero derivative of positive order. -/
theorem exists_iteratedFDeriv_ne_zero {f : E → ℂ} {x : E} (ha : AnalyticAt ℂ f x)
    (hn : ¬ (f =ᶠ[𝓝 x] fun _ ↦ f x)) :
    ∃ n : ℕ, 0 < n ∧ iteratedFDeriv ℂ n f x ≠ 0 := by
  by_contra! hzero
  obtain ⟨p, r, hp⟩ := ha
  apply hn
  have hball : ∀ᶠ z in 𝓝 x, z - x ∈ Metric.eball (0 : E) r := by
    have hc : ContinuousAt (fun z : E ↦ z - x) x := continuousAt_id.sub continuousAt_const
    apply hc.preimage_mem_nhds
    simpa using Metric.eball_mem_nhds (0 : E) hp.r_pos
  filter_upwards [hball] with z hz
  have hsum := hp.hasSum_iteratedFDeriv hz
  have hs : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x (fun _ ↦ z - x)) (f x) := by
    convert hasSum_single (0 : ℕ) (fun b hb ↦ ?_) using 1
    · simp
    · simp [hzero b (Nat.pos_of_ne_zero hb)]
  simpa using hsum.unique hs

omit [FiniteDimensional ℂ E] in
/-- The equation need only be regular at one point of the critical set. -/
theorem exists_regular_equation_of_critical {f : E → ℂ} {S : Set E}
    (ha : AnalyticOnNhd ℂ f S) (hc : ∀ x ∈ S, fderiv ℂ f x = 0)
    (hn : ∃ x ∈ S, ¬ (f =ᶠ[𝓝 x] fun _ ↦ f x)) :
    ∃ g : E → ℂ, AnalyticOnNhd ℂ g S ∧ (∀ x ∈ S, g x = 0) ∧
      ∃ x ∈ S, fderiv ℂ g x ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀, hnon⟩ := hn
  obtain ⟨n₀, hn₀, hne₀⟩ := exists_iteratedFDeriv_ne_zero (ha x₀ hx₀) hnon
  let P : ℕ → Prop := fun n ↦ 0 < n ∧ ∃ x ∈ S, iteratedFDeriv ℂ n f x ≠ 0
  have hex : ∃ n, P n := ⟨n₀, hn₀, x₀, hx₀, hne₀⟩
  let k := Nat.find hex
  have hk := Nat.find_spec hex
  obtain ⟨hkpos, x, hx, hkne⟩ := hk
  change 0 < k at hkpos
  change iteratedFDeriv ℂ k f x ≠ 0 at hkne
  have hmin : ∀ n, 0 < n → n < k → ∀ y ∈ S, iteratedFDeriv ℂ n f y = 0 := by
    intro n hpos hlt y hy
    by_contra hne
    exact (Nat.find_min hex hlt) ⟨hpos, y, hy, hne⟩
  have hkone : k ≠ 1 := by
    intro he
    apply hkne
    rw [he]
    ext v
    simp [iteratedFDeriv_one_apply, hc x hx]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
  change k = n.succ at hn
  rw [hn] at hkne hkone hmin
  have hnpos : 0 < n := by
    by_contra h
    have : n = 0 := Nat.eq_zero_of_not_pos h
    apply hkone
    simp [this]
  have hnlt : n < n.succ := Nat.lt_succ_self n
  have hzero := hmin n hnpos hnlt
  obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → E, iteratedFDeriv ℂ (n + 1) f x v ≠ 0 := by
    by_contra h
    push Not at h
    apply hkne
    ext v
    simpa using h v
  let T : Set E := {y | AnalyticAt ℂ f y}
  have hT : IsOpen T := isOpen_analyticAt ℂ f
  have hdf : AnalyticOnNhd ℂ (iteratedFDeriv ℂ n f) T :=
    (show AnalyticOnNhd ℂ f T from fun _ h ↦ h).iteratedFDeriv_of_isOpen hT n
  let g : E → ℂ := fun y ↦ iteratedFDeriv ℂ n f y (Fin.tail v)
  refine ⟨g, ?_, ?_, x, hx, ?_⟩
  · intro y hy
    have hh := hdf y (ha y hy)
    exact ContinuousMultilinearMap.analyticAt_apply.comp (AnalyticAt.prod hh analyticAt_const)
  · intro y hy
    change iteratedFDeriv ℂ n f y _ = 0
    rw [hzero y hy]
    rfl
  · have hdiff := (hdf x (ha x hx)).differentiableAt
    have he := hdiff.iteratedFDeriv_succ_apply_left' (m := v)
    intro heq
    apply hv
    rw [he, heq]
    rfl

end ComplexGeometry
