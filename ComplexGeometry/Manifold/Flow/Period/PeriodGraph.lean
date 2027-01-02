module

import ComplexGeometry.Fibration.Section.LocalSectionParameter
public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Manifold.Flow.Global.OrbitCoordinate
import ComplexGeometry.Manifold.Submersion.SubmersionSection

/-!
# Local holomorphic continuation and isolation of a period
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

include e hp hF ho hb hd hn hc

theorem exists_period_graph (hs : b ∈ range p) (ht : t ∈ timePeriods p F b) :
    ∃ g : B → ℂ, g b = t ∧
      (∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ g c ∧ g c ∈ timePeriods p F c) ∧
      ∀ᶠ z in 𝓝 (t,b), z.1 ∈ timePeriods p F z.2 → z.1 = g z.2 := by
  obtain ⟨x,rfl⟩ := hs
  obtain ⟨W,σ,hw,hx,hσ,hpσ⟩ := exists_local_section_of_surjective_mfderiv e hp (hd x hb)
  have hσ' : ∀ᶠ c in 𝓝 (p x), ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ σ c ∧ p (σ c) = c :=
    (W.isOpen.eventually_mem hw).mono fun c hc ↦
      ⟨(hσ c hc).contMDiffAt (W.isOpen.mem_nhds hc),hpσ c hc⟩
  have he : F t (σ (p x)) = σ (p x) :=
    (hF.mem_timePeriods_iff_all hb).mp ht _ (hpσ _ hw)
  have hn' : V (F t (σ (p x))) ≠ 0 := by rw [he,hx]; exact hn _ hb
  have hl := isLocalDiffeomorphAt_orbit_coordinate e hp hF ho hb hσ' hn'
  obtain ⟨g,hg,hm,hi⟩ := exists_section_parameter hl
    ((orbit_coordinate_properties hF ho hb hσ' t).mono fun _ hy ↦ hy.2) hσ' he
  refine ⟨g,hg,?_,?_⟩
  · filter_upwards [ho.eventually_mem hb,hm,hσ'] with c hcu hmc hpc
    have ha := regularFiberAtlas e hp c (fun y hy ↦ hd y (hy ▸ hcu))
    exact ⟨hmc.1,(hF.mem_timePeriods_iff hcu ha (fun y hy ↦ hn y (hy ▸ hcu))
      (hc c hcu) hpc.2).mpr hmc.2⟩
  · have h₂ : Tendsto Prod.snd (𝓝 (t,p x)) (𝓝 (p x)) := continuousAt_snd
    filter_upwards [hi,h₂.eventually hσ',h₂.eventually (ho.eventually_mem hb)]
      with z hz hσz hU
    exact fun h ↦ hz ((hF.mem_timePeriods_iff_all hU).mp h _ hσz.2)

theorem exists_period_continuation (hs : b ∈ range p) (ht : t ∈ timePeriods p F b) :
    ∃ g : B → ℂ, g b = t ∧ ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ g b ∧
      ∀ᶠ c in 𝓝 b, g c ∈ timePeriods p F c := by
  obtain ⟨g,hg,hm,_⟩ := hF.exists_period_graph e hp ho hb hd hn hc hs ht
  exact ⟨g,hg,hm.self_of_nhds.1,hm.mono fun _ h ↦ h.2⟩

end ComplexGeometry.IsEntireFiberFlow
