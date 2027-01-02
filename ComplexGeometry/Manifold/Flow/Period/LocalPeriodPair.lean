module

import ComplexGeometry.Topology.Lattice.StablePeriodPair
import ComplexGeometry.Manifold.Flow.Period.PeriodIsolation
public import ComplexGeometry.Manifold.Flow.Global.TimePeriods
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair
import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Manifold.Flow.Period.PeriodGraph

/-!
# Local holomorphic bases for the entire period group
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

theorem continue_periodPair [T2Space X] (hs : b ∈ range p) {P : PeriodPair}
    (he : timePeriods p F b = P.lattice) :
    ∃ u v : B → ℂ, u b = P.ω₁ ∧ v b = P.ω₂ ∧ ∀ᶠ c in 𝓝 b,
      ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ u c ∧ ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ v c ∧
      LinearIndependent ℝ ![u c,v c] ∧ timePeriods p F c = Submodule.span ℤ {u c,v c} := by
  have h₁ : P.ω₁ ∈ timePeriods p F b := by rw [he]; exact P.ω₁_mem_lattice
  have h₂ : P.ω₂ ∈ timePeriods p F b := by rw [he]; exact P.ω₂_mem_lattice
  obtain ⟨u,hu,hu',_⟩ := hF.exists_period_graph e hp ho hb hd hn hc hs h₁
  obtain ⟨v,hv,hv',_⟩ := hF.exists_period_graph e hp ho hb hd hn hc hs h₂
  have hi : LinearIndependent ℝ ![u b,v b] := by rw [hu,hv]; exact P.indep
  have he' : timePeriods p F b = Submodule.span ℤ {u b,v b} := by rw [hu,hv]; exact he
  have hh := eventually_periodPair hu'.self_of_nhds.1.continuousAt hv'.self_of_nhds.1.continuousAt
    hi he' (hu'.mono fun _ h ↦ h.2) (hv'.mono fun _ h ↦ h.2)
    (fun _ h ↦ hF.eventually_no_other_period e hp ho hb hd hn hc hs h)
  exact ⟨u,v,hu,hv,((hu'.and hv').and hh).mono fun _ h ↦ ⟨h.1.1.1,h.1.2.1,h.2⟩⟩

theorem exists_local_periodPair [T2Space X] (hpr : IsProperMap p) (hs : b ∈ range p) :
    ∃ u v : B → ℂ, ∀ᶠ c in 𝓝 b,
      ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ u c ∧ ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ v c ∧
      LinearIndependent ℝ ![u c,v c] ∧ timePeriods p F c = Submodule.span ℤ {u c,v c} := by
  let : CompactSpace ↥(p ⁻¹' {b}) :=
    isCompact_iff_compactSpace.mp (hpr.isCompact_preimage isCompact_singleton)
  let A := regularFiberAtlas e hp b (fun y hy ↦ hd y (hy ▸ hb))
  obtain ⟨x,hx⟩ := hs
  obtain ⟨_,_⟩ := hF.timePeriods_lattice hb A (fun y hy ↦ hn y (hy ▸ hb)) (hc b hb) hx
  obtain ⟨P,hP⟩ := exists_periodPair (timePeriods p F b)
  obtain ⟨u,v,_,_,huv⟩ := hF.continue_periodPair e hp ho hb hd hn hc ⟨x,hx⟩ hP.symm
  exact ⟨u,v,huv⟩

end ComplexGeometry.IsEntireFiberFlow
