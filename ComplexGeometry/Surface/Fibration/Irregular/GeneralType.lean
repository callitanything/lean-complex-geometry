module

import ComplexGeometry.Surface.OneForm.IrregularityOne
import ComplexGeometry.Surface.Fibration.Divisor.GeneralTypeGenus
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup

/-!
# High genus of the period fibers in irregularity one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsSurfaceOfGeneralType.exists_high_genus_fibration
    (h : IsSurfaceOfGeneralType E X) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hb : 2 ≤ firstBettiNumber X) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p), Surjective p ∧ IsOpenMap p ∧
      (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = 1 ∧
      (∀ c, 2 ≤ LineCocycle.arithmeticGenus (fiberDivisorSection hp c)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : C)
        (hr : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
        2 ≤ (regularFiberAtlas e hp c hr).genus := by
  obtain ⟨C,t,c,u,hT,hK,hC,hn,p,hp,hs,ho,hf,hg⟩ :=
    exists_genus_one_map_of_irregularity_one h.1.dimension hq hb
  refine ⟨C,t,c,u,hT,hK,hC,hn,p,hp,hs,ho,hf,hg,h.two_le_arithmeticGenus_fiber hp hs,?_⟩
  intro e y hr
  exact h.two_le_genus_regularFiber hp hs y e hr (hf y)

end ComplexGeometry
