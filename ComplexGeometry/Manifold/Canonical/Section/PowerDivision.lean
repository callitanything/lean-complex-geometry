module

public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
import ComplexGeometry.Analysis.Removable.PowerQuotient
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import ComplexGeometry.Manifold.Canonical.Section.PowerIdentity

/-!
# Dividing canonical sections in different degrees

If the powers of two sections giving the same degree are proportional,
their quotient in the positive difference degree extends across all
common zeros. In particular nonvanishing in degrees two and three gives
nonvanishing in degree one when the sixth plurigenus is at most one.
See Compact Complex Surfaces, second edition, VI §4, p. 253.
-/

public section

open Function Set Module
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {m n a b : ℕ}

theorem div_mem_canonicalPower_of_pow_eq {f g : M → ℂ} {c : ℂ}
    (hf : f ∈ canonicalPower E M (n : ℤ)) (hg : g ∈ canonicalPower E M (m : ℤ))
    (ha : 0 < a) (hab : a < b) (hd : n * a = m * b)
    (he : ∀ z, f z ^ a = c * g z ^ b) :
    f / g ∈ canonicalPower E M ((n - m : ℕ) : ℤ) := by
  have hmn : m ≤ n := by
    by_contra hnot
    have hnm : n < m := by omega
    have h₁ : n * a < m * a := Nat.mul_lt_mul_of_pos_right hnm ha
    have h₂ : m * a ≤ m * b := Nat.mul_le_mul_left m (le_of_lt hab)
    omega
  intro p
  let e := chartAt E p
  let F : E → ℂ := powerCoeff E (n : ℤ) f p ∘ e.symm
  let G : E → ℂ := powerCoeff E (m : ℤ) g p ∘ e.symm
  have hF : DifferentiableOn ℂ F e.target := by
    have h := (mem_canonicalPower_iff.mp hf p).comp contMDiffOn_chart_symm
      (fun z hz ↦ e.map_target hz)
    exact h.contDiffOn.differentiableOn (by simp)
  have hG : DifferentiableOn ℂ G e.target := by
    have h := (mem_canonicalPower_iff.mp hg p).comp contMDiffOn_chart_symm
      (fun z hz ↦ e.map_target hz)
    exact h.contDiffOn.differentiableOn (by simp)
  have he' : ∀ z ∈ e.target, F z ^ a = c * G z ^ b := by
    intro z hz
    simp only [F, G, Function.comp_apply, powerCoeff, zpow_natCast, mul_pow, ← pow_mul, hd, he]
    ring
  have hQ := differentiableOn_div_of_pow_eq e.open_target hF hG ha hab he'
  have hQmd : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (fun z ↦ F z / G z) e.target :=
    (hQ.analyticOnNhd_of_finiteDimensional e.open_target).contDiffOn_of_completeSpace.contMDiffOn
  apply (hQmd.comp contMDiffOn_chart (fun z hz ↦ e.map_source hz)).congr
  intro z hz
  have ht := transition_ne_zero (mem_chart_source E z) hz
  have hpow : transition E z p z ^ ((n - m : ℕ) : ℤ) =
      transition E z p z ^ (n : ℤ) / transition E z p z ^ (m : ℤ) := by
    rw [Nat.cast_sub hmn, zpow_sub₀ ht]
  change powerCoeff E ((n - m : ℕ) : ℤ) (f / g) p z = F (e z) / G (e z)
  simp only [F, G, Function.comp_apply, e.left_inv hz, powerCoeff, Pi.div_apply, hpow]
  ring

variable (E M) [CompactSpace M] [T2Space M]

theorem plurigenus_sub_pos_of_common_multiple (hm : 0 < plurigenus E M m)
    (hn : 0 < plurigenus E M n) (ha : 0 < a) (hab : a < b)
    (hd : n * a = m * b) (h : plurigenus E M (n * a) ≤ 1) :
    0 < plurigenus E M (n - m) := by
  obtain ⟨f, hf, hf0⟩ := (plurigenus_pos_iff E M n).mp hn
  obtain ⟨g, hg, hg0⟩ := (plurigenus_pos_iff E M m).mp hm
  have hfpa : f ^ a ∈ canonicalPower E M ((n * a : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul] using pow_mem_canonicalPower hf a
  have hgp : g ^ b ∈ canonicalPower E M ((n * a : ℕ) : ℤ) := by
    simpa only [Nat.cast_mul, hd] using pow_mem_canonicalPower hg b
  have hfp0 : f ^ a ≠ 0 := by
    intro hz
    apply hf0
    funext x
    have hx := congrFun hz x
    exact (eq_zero_of_pow_eq_zero (by simpa using hx))
  have hgp0 : g ^ b ≠ 0 := by
    intro hz
    apply hg0
    funext x
    have hx := congrFun hz x
    exact (eq_zero_of_pow_eq_zero (by simpa using hx))
  have hp : 0 < plurigenus E M (n * a) :=
    (plurigenus_pos_iff E M _).mpr ⟨f ^ a, hfpa, hfp0⟩
  have hr : finrank ℂ (canonicalPower E M ((n * a : ℕ) : ℤ)) = 1 := by
    change plurigenus E M (n * a) = 1
    omega
  let G : canonicalPower E M ((n * a : ℕ) : ℤ) := ⟨g ^ b, hgp⟩
  have hG : G ≠ 0 := by
    intro hz
    apply hgp0
    exact congrArg Subtype.val hz
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hG).mp hr ⟨f ^ a, hfpa⟩
  have he (x : M) : f x ^ a = c * g x ^ b := by
    have hx := congrFun (congrArg Subtype.val hc) x
    simpa [G, smul_eq_mul] using hx.symm
  have hdiv := div_mem_canonicalPower_of_pow_eq hf hg ha hab hd he
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
  have hxg : g x ≠ 0 := by
    intro hz
    exact pow_ne_zero a hx ((he x).trans (by rw [hz, zero_pow (ha.trans hab).ne', mul_zero]))
  have hdiv0 : f / g ≠ 0 := fun hz ↦ div_ne_zero hx hxg (congrFun hz x)
  exact (plurigenus_pos_iff E M _).mpr ⟨f / g, hdiv, hdiv0⟩

theorem plurigenus_one_pos_of_two_three (h₂ : 0 < plurigenus E M 2)
    (h₃ : 0 < plurigenus E M 3) (h₆ : plurigenus E M 6 ≤ 1) :
    0 < plurigenus E M 1 := by
  have h := plurigenus_sub_pos_of_common_multiple E M (m := 2) (n := 3)
    (a := 2) (b := 3) h₂ h₃ (by decide) (by decide) (by decide) (by simpa using h₆)
  simpa using h

end ComplexGeometry
