module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-!
# The period lattice as the pole set of the Weierstrass function
-/

@[expose] public noncomputable section

open Function Filter Set Metric
open scoped Topology

namespace ComplexGeometry

open scoped PeriodPair

/-- Equality of two meromorphic germs propagates to equality of all
orders, even if their assigned values at the poles differ. -/
theorem meromorphicOrderAt_eq_of_punctured {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : Meromorphic g) {x : ℂ} (he : f =ᶠ[𝓝[≠] x] g) (y : ℂ) :
    meromorphicOrderAt f y = meromorphicOrderAt g y := by
  have h : MeromorphicOn (f - g) univ := hf.meromorphicOn.sub hg.meromorphicOn
  have h₀ : meromorphicOrderAt (f - g) x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (he.mono fun z hz ↦ sub_eq_zero.mpr hz)
  have h₁ := h.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ x) (mem_univ y) h₀
  exact meromorphicOrderAt_congr ((meromorphicOrderAt_eq_top_iff.mp h₁).mono
    fun z hz ↦ sub_eq_zero.mp hz)

theorem mem_lattice_iff_pole (P : PeriodPair) (z : ℂ) :
    z ∈ P.lattice ↔ meromorphicOrderAt P.weierstrassP z < 0 := by
  refine ⟨fun hz ↦ ?_,fun hz ↦ Classical.byContradiction fun h ↦ ?_⟩
  · rw [P.order_weierstrassP z hz]
    exact WithTop.coe_lt_coe.mpr (show (-2 : ℤ) < 0 by decide)
  exact hz.not_ge (P.analyticOnNhd_weierstrassP z h).meromorphicOrderAt_nonneg

theorem lattice_eq_of_weierstrassP_germ {P Q : PeriodPair} {x : ℂ}
    (he : P.weierstrassP =ᶠ[𝓝[≠] x] Q.weierstrassP) : P.lattice = Q.lattice := by
  ext z
  rw [mem_lattice_iff_pole,mem_lattice_iff_pole,meromorphicOrderAt_eq_of_punctured
    P.meromorphic_weierstrassP Q.meromorphic_weierstrassP he]

theorem analyticOrderAt_weierstrassP_sub_ne_top (P : PeriodPair) (x c : ℂ) :
    analyticOrderAt (fun z ↦ P.weierstrassP z - c) x ≠ ⊤ := by
  intro h
  have he : P.weierstrassP =ᶠ[𝓝 x] fun _ ↦ c :=
    (analyticOrderAt_eq_top.mp h).mono fun z hz ↦ sub_eq_zero.mp hz
  have ho := meromorphicOrderAt_eq_of_punctured P.meromorphic_weierstrassP
    (g := fun _ ↦ c) (by fun_prop) (he.filter_mono nhdsWithin_le_nhds) 0
  have hn := (mem_lattice_iff_pole P 0).mp (zero_mem _)
  rw [ho] at hn
  exact hn.not_ge analyticAt_const.meromorphicOrderAt_nonneg

end ComplexGeometry
