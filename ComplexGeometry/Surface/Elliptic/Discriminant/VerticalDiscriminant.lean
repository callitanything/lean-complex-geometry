module

public import ComplexGeometry.Fibration.Period.Discriminant.Polynomial
import ComplexGeometry.Surface.Elliptic.Discriminant.PeriodSumSection
public import ComplexGeometry.Surface.Elliptic.Flow.VerticalFlow

/-!
# The discriminant section with its value on every regular fiber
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
  [T2Space X] {F : κ → ℂ → X → X}
  (hF : ∀ i, IsEntireFiberFlow p (verticalField hp hs R U hU e i)
    (verticalFlowDomain hp R e i) (F i))
  (hc : ∀ c, IsConnected (p ⁻¹' {c}))

include hF hc

theorem exists_vertical_discriminant :
    ∃ (s : (R.power (-4)).sections) (t : (R.power (-6)).sections),
      ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
        (R.power (-4)).coeff s.val i b = latticeSum (timePeriods p (F i) b) 4 ∧
        (R.power (-6)).coeff t.val i b = latticeSum (timePeriods p (F i) b) 6 ∧
        ∀ P : PeriodPair, timePeriods p (F i) b = P.lattice →
          (R.power (-12)).coeff (R.periodDiscriminantSection s t).val i b =
            P.g₂ ^ 3 - 27 * P.g₃ ^ 2 := by
  obtain ⟨s,h₄⟩ := (existsUnique_periodSumSection hp hs R U hU e hF hc
    (k := 4) (by decide)).exists
  obtain ⟨t,h₆⟩ := (existsUnique_periodSumSection hp hs R U hU e hF hc
    (k := 6) (by decide)).exists
  refine ⟨s,t,fun i b hb ↦ ⟨h₄ i b hb,h₆ i b hb,?_⟩⟩
  intro P he
  rw [R.coeff_periodDiscriminantSection]
  have h₄' : (R.power (-4)).coeff s.val i b = latticeSum (timePeriods p (F i) b) 4 := h₄ i b hb
  have h₆' : (R.power (-6)).coeff t.val i b = latticeSum (timePeriods p (F i) b) 6 := h₆ i b hb
  rw [h₄',h₆',he,periodDiscriminant_eq]

end ComplexGeometry
