module

import ComplexGeometry.Surface.Fibration.Ramification.SteinTest
import ComplexGeometry.Surface.Classification.Table.GeneralTypeZero
import ComplexGeometry.Surface.Intersection.Twisted.EulerBound
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# The Euler number over a curve of positive genus without a connected fiber hypothesis
-/

@[expose] public noncomputable section

open Module Function Set TauCeti IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open scoped ENat TauCeti.ComplexManifold

section

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hp hs hm h in
/-- No connectedness assumption on the fibers of the given surjection. -/
theorem IsMinimalSurface.eulerChar_eq_zero_iff_positive_genus_map (hg : 0 < curveGenus B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ curveGenus B = 1 ∧
      ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨ι,L,V,hV,hf,ht,he⟩ := hm.exists_generalType_stein_test hp hs h hg
  obtain ⟨hle,hiff⟩ := L.twisted_euler_bound hm.dimension V hV hf
  rw [← he, ← hiff]
  omega

include hm h in
theorem IsMinimalSurface.exists_submersion_of_small_irregularity
    (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → eulerChar X = 0 ∧
    finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ firstBettiNumber X = 2 ∧
    bettiNumber X 2 = 2 ∧ ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p), Surjective p ∧ IsOpenMap p ∧
      (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = 1 ∧
      (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
      (∀ c, 2 ≤ LineCocycle.arithmeticGenus (fiberDivisorSection hp c)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : C)
        (hr : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
        2 ≤ (regularFiberAtlas e hp c hr).genus := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  intro he
  rcases hm.small_irregularity_euler_alternative h hq with hx|⟨hx,hq',ha,hb,hf⟩
  · exact (he.not_gt hx).elim
  obtain ⟨C,t,c,u,v,w,a,b,r,hr,hs',ho,hc,hg,hF,hrg⟩ := hf
  have hd := ((hm.eulerChar_eq_zero_iff_positive_genus_map hr hs' h (by omega)).mp hx).2
  exact ⟨hx,hq',ha,hb,C,t,c,u,v,w,a,b,r,hr,hs',ho,hc,hg,hd,hF,hrg⟩

end

end ComplexGeometry
