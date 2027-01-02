module

import ComplexGeometry.Manifold.Flow.Period.LocalPeriodPair
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalFlow
import ComplexGeometry.Manifold.Flow.Period.PeriodGraph

/-!
# Holomorphic period pairs in each base frame
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)

variable {i : κ} {F : ℂ → X → X}
  (hF : IsEntireFiberFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) F)
  (hc : ∀ c, IsConnected (p ⁻¹' {c})) {b : B} (hb : b ∈ verticalFlowDomain hp R e i)

include hF hc hb

theorem vertical_period_graph {t : ℂ} (ht : t ∈ timePeriods p F b) :
    ∃ g : B → ℂ, g b = t ∧
      (∀ᶠ c in 𝓝 b, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g c ∧ g c ∈ timePeriods p F c) ∧
      ∀ᶠ z in 𝓝 (t,b), z.1 ∈ timePeriods p F z.2 → z.1 = g z.2 :=
  hF.exists_period_graph e hp (verticalFlowDomain hp R e i).isOpen hb
    (fun y hy ↦ ((mem_regularValueOpen e hp _ _).mp hy.2) y rfl)
    (fun _ hy ↦ verticalField_ne_zero_of_regular hp hs R U hU e hy.1
      ((mem_regularValueOpen e hp _ _).mp hy.2))
    (fun c _ ↦ (hc c).isPreconnected) (hs b) ht

theorem vertical_periodPair [T2Space X] :
    ∃ u v : B → ℂ, ∀ᶠ c in 𝓝 b,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u c ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ v c ∧
      LinearIndependent ℝ ![u c,v c] ∧ timePeriods p F c = Submodule.span ℤ {u c,v c} :=
  hF.exists_local_periodPair e hp (verticalFlowDomain hp R e i).isOpen hb
    (fun y hy ↦ ((mem_regularValueOpen e hp _ _).mp hy.2) y rfl)
    (fun _ hy ↦ verticalField_ne_zero_of_regular hp hs R U hU e hy.1
      ((mem_regularValueOpen e hp _ _).mp hy.2))
    (fun c _ ↦ (hc c).isPreconnected) hp.continuous.isProperMap (hs b)

end ComplexGeometry
