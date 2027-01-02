module

import ComplexGeometry.Algebra.Lattice.Complex.CenteredPeriodSquare
public import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair

/-!
# Uniform exclusion of additional periods in the centered square
-/

@[expose] public noncomputable section

open Function Filter Set Metric Module
open scoped Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] {b : B}
  {L : B → Submodule ℤ ℂ} {u v : B → ℂ}

theorem eventually_forall_on_compact {K : Type*} [TopologicalSpace K] {s : Set K}
    (hs : IsCompact s) {P : K × B → Prop}
    (h : ∀ x ∈ s, ∀ᶠ z in 𝓝 (x,b), P z) :
    ∀ᶠ c in 𝓝 b, ∀ x ∈ s, P (x,c) := by
  have hsub : s ×ˢ {b} ⊆ interior {z | P z} := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = b at hy
    subst y
    exact mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨W,U,_,ho,hw,hu,hWU⟩ := generalized_tube_lemma hs isCompact_singleton
    isOpen_interior hsub
  filter_upwards [ho.mem_nhds (hu (mem_singleton b))] with c hc
  exact fun x hx ↦ interior_subset (hWU (show (x,c) ∈ W ×ˢ U from ⟨hw hx,hc⟩))

theorem eventually_independent_periods (hu : ContinuousAt u b) (hv : ContinuousAt v b)
    (hi : LinearIndependent ℝ ![u b,v b]) :
    ∀ᶠ c in 𝓝 b, LinearIndependent ℝ ![u c,v c] := by
  have h : ContinuousAt (fun c ↦ ![u c,v c]) b := by
    rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact hu
    · exact hv
  exact h.eventually hi.eventually

theorem eventually_small_periods (hu : ContinuousAt u b) (hv : ContinuousAt v b)
    (hi : LinearIndependent ℝ ![u b,v b]) (he : L b = Submodule.span ℤ {u b,v b})
    (hm : ∀ t : ℂ, (t ∈ L b → t = 0) →
      ∀ᶠ z in 𝓝 (t,b), z.1 ∈ L z.2 → z.1 = 0) :
    ∀ᶠ c in 𝓝 b, ∀ w ∈ closedBall (0 : ℝ × ℝ) (1 / 2),
      periodMap (u c) (v c) w ∈ L c → periodMap (u c) (v c) w = 0 := by
  let P : PeriodPair := ⟨u b,v b,hi⟩
  let f (z : (ℝ × ℝ) × B) := (periodMap (u z.2) (v z.2) z.1,z.2)
  apply eventually_forall_on_compact (P := fun z ↦ (f z).1 ∈ L (f z).2 → (f z).1 = 0)
    (isCompact_closedBall _ _)
  intro w hw
  have h : ContinuousAt f (w,b) := by
    have hu' : ContinuousAt (fun z : (ℝ × ℝ) × B ↦ u z.2) (w,b) :=
      hu.comp continuousAt_snd
    have hv' : ContinuousAt (fun z : (ℝ × ℝ) × B ↦ v z.2) (w,b) :=
      hv.comp continuousAt_snd
    simp only [f,periodMap_apply]
    fun_prop
  refine h.eventually (hm (periodMap (u b) (v b) w) ?_)
  rw [he]
  exact period_eq_zero_of_small_coordinates (P := P) hw

end ComplexGeometry
