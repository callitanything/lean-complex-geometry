module

import ComplexGeometry.Surface.Fibration.Irregular.GeneralType
import ComplexGeometry.Surface.Classification.Table.SmallIrregularity
import ComplexGeometry.Surface.Fibration.Intersection.GeneralTypeRank
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Classification.Table.GeneralTypeBetti

/-!
# The only possible Euler number at most zero in small irregularity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hm h in
/-- Either the Euler number is positive, or the surface maps to a curve of
genus one with all arithmetic genera at least two. -/
theorem IsMinimalSurface.small_irregularity_euler_alternative
    (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X ∨ eulerChar X = 0 ∧
    finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ firstBettiNumber X = 2 ∧
    bettiNumber X 2 = 2 ∧ ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p), Surjective p ∧ IsOpenMap p ∧
      (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = 1 ∧
      (∀ c, 2 ≤ LineCocycle.arithmeticGenus (fiberDivisorSection hp c)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : C)
        (hr : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
        2 ≤ (regularFiberAtlas e hp c hr).genus := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  by_cases he : 0 < eulerChar X
  · exact .inl he
  obtain ⟨hq',h₁,h₂⟩ := hm.small_irregularity_of_eulerChar_nonpos h hq (le_of_not_gt he)
  have hf := h.exists_high_genus_fibration hq' h₁.ge
  have hr : 2 ≤ bettiNumber X 2 := by
    obtain ⟨C,t,c,u,v,w,a,b,p,hp,hs,_⟩ := hf
    exact h.two_le_secondBetti_of_surjective hp hs
  have ht := h₂.antisymm hr
  exact .inr ⟨(eulerChar_eq_zero_iff_secondBetti_of_firstBetti_two hm.dimension h₁).mpr ht,
    hq',h₁,ht,hf⟩

include hm h in
theorem IsMinimalSurface.eulerChar_nonneg_of_small_irregularity
    (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 ≤ eulerChar X := by
  rcases hm.small_irregularity_euler_alternative h hq with he|⟨he,_⟩
  · exact he.le
  · exact he.ge

end ComplexGeometry
