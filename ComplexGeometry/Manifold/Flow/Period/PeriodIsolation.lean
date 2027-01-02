module

import ComplexGeometry.Manifold.Flow.Period.PeriodGraph
public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import ComplexGeometry.Manifold.Submersion.SubmersionSection

/-!
# Persistence of the exclusion of nonzero periods
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEntireFiberFlow

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,D) ∞ B]
  {p : X → B} {V : X → E} {U : Set B} {F : ℂ → X → X} {b : B}
  {σ : B → X} {t : ℂ}
  (e : E ≃ₗ[ℂ] ℂ × D) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p)
  (hF : IsEntireFiberFlow p V U F) (ho : IsOpen U) (hb : b ∈ U)
  (hd : ∀ y, p y ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,D) p y))
  (hn : ∀ y, p y ∈ U → V y ≠ 0)
  (hc : ∀ c ∈ U, IsPreconnected (p ⁻¹' {c}))

include e hp hF ho hb hd

theorem eventually_not_period [T2Space X] (ht : t ∉ timePeriods p F b) :
    ∀ᶠ z in 𝓝 (t,b), z.1 ∉ timePeriods p F z.2 := by
  rw [hF.mem_timePeriods_iff_all hb] at ht
  push Not at ht
  obtain ⟨x,rfl,ht⟩ := ht
  obtain ⟨W,σ,hw,hx,hσ,hpσ⟩ := exists_local_section_of_surjective_mfderiv e hp (hd x hb)
  have h₁ : ContinuousAt (fun z : ℂ × B ↦ σ z.2) (t,p x) :=
    ((hσ _ hw).contMDiffAt (W.isOpen.mem_nhds hw)).continuousAt.tendsto.comp
      (show Tendsto Prod.snd (𝓝 (t,p x)) (𝓝 (p x)) from continuousAt_snd)
  have h₂ : ContinuousAt (fun z : ℂ × B ↦ F z.1 (σ z.2)) (t,p x) := by
    have hu : p (σ (p x)) ∈ U := by rw [hx]; exact hb
    exact (hF.holomorphic hu t).continuousAt.tendsto.comp (continuousAt_fst.prodMk_nhds h₁)
  have hne : (F t (σ (p x)), σ (p x)) ∈ (diagonal X)ᶜ := by rw [hx]; exact ht
  filter_upwards [(h₂.prodMk_nhds h₁).eventually (isClosed_diagonal.isOpen_compl.eventually_mem hne),
    continuousAt_snd.eventually (W.isOpen.eventually_mem hw),
    continuousAt_snd.eventually (ho.eventually_mem hb)] with z hz hW hU
  intro hm
  apply hz
  have he : Periodic (fun w ↦ F w (σ z.2)) z.1 := (mem_timePeriods.mp hm) _ (hpσ _ hW)
  have hu : p (σ z.2) ∈ U := by rw [hpσ _ hW]; exact hU
  exact (hF.mem_periods_iff hu).mp he

include hn hc

theorem eventually_period_zero (hs : b ∈ range p) :
    ∀ᶠ z in 𝓝 ((0 : ℂ),b), z.1 ∈ timePeriods p F z.2 → z.1 = 0 := by
  obtain ⟨g,_,_,hi⟩ := hF.exists_period_graph e hp ho hb hd hn hc hs (Submodule.zero_mem _)
  have ht : Tendsto (fun c ↦ ((0 : ℂ),c)) (𝓝 b) (𝓝 (0,b)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have hz : ∀ᶠ c in 𝓝 b, 0 = g c :=
    (ht.eventually hi).mono fun c h ↦ h (Submodule.zero_mem _)
  filter_upwards [hi,continuousAt_snd.eventually hz] with z h h'
  exact fun hm ↦ (h hm).trans h'.symm

theorem eventually_no_other_period [T2Space X] (hs : b ∈ range p)
    (ht : t ∈ timePeriods p F b → t = 0) :
    ∀ᶠ z in 𝓝 (t,b), z.1 ∈ timePeriods p F z.2 → z.1 = 0 := by
  by_cases hh : t ∈ timePeriods p F b
  · rw [ht hh]
    exact hF.eventually_period_zero e hp ho hb hd hn hc hs
  · exact (hF.eventually_not_period e hp ho hb hd hh).mono fun _ h k ↦ False.elim (h k)

end ComplexGeometry.IsEntireFiberFlow
