module

import ComplexGeometry.Surface.Fibration.Ramification.GeneralType
import ComplexGeometry.Surface.Intersection.Twisted.EulerBound
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.Intersection.NefOnCurves
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Fibration.Ramification.EulerTest

/-!
# Euler characteristics of compact surfaces mapping onto a curve
-/

@[expose] public noncomputable section

open Function Module Set TauCeti ComplexGeometry.LineCocycle
open scoped ContDiff Manifold

namespace ComplexGeometry

open scoped TauCeti.ComplexManifold

section

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B] (d : finrank ℂ E = 2)
  (hK : (canonicalLine E X).IsNefOnCurves d)

include hs hK in
/-- The bound uses the arithmetic genus of any one full fiber.
For the equality criterion its genus must differ from one. -/
theorem eulerChar_fibration_lower_bound (b : B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (2 * (curveGenus B : ℤ) - 2) * (2 * arithmeticGenus (fiberDivisorSection hp b) - 2) ≤
      eulerChar X ∧
    ((∀ c, IsConnected (p ⁻¹' {c})) → arithmeticGenus (fiberDivisorSection hp b) ≠ 1 →
      (eulerChar X = (2 * (curveGenus B : ℤ) - 2) * (2 * arithmeticGenus (fiberDivisorSection hp b) - 2) ↔
        ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨ι,L,V,hv,hf,ht,he⟩ := exists_relativeTangent_euler_test hp hs d hK b
  obtain ⟨hle,heq⟩ := L.twisted_euler_bound d V hv hf
  refine ⟨ht.trans hle,fun hc hg ↦ ?_⟩
  rw [he hc hg, ← heq]
  omega

end

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hs h hm hp

theorem IsMinimalSurface.eulerChar_ge_of_positive_base_genus (hg : 0 < curveGenus B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    4 * (curveGenus B : ℤ) - 4 ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨ι,L,V,hV,hf,ht,_⟩ := hm.exists_generalType_fibration_test hp hs h hg
  exact ht.trans (L.twisted_euler_bound hm.dimension V hV hf).1

theorem IsMinimalSurface.eulerChar_pos_of_high_base_genus (hg : 2 ≤ curveGenus B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  have hle := hm.eulerChar_ge_of_positive_base_genus hp hs h (by omega)
  exact lt_of_lt_of_le (by omega) hle

theorem IsMinimalSurface.eulerChar_zero_iff_of_genus_one_base
    (hg : curveGenus B = 1) (hc : ∀ b, IsConnected (p ⁻¹' {b})) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨ι,L,V,hV,hf,ht,he⟩ := hm.exists_generalType_fibration_test hp hs h (by omega)
  obtain ⟨hle,heq⟩ := L.twisted_euler_bound hm.dimension V hV hf
  change eulerChar X = 0 ↔ _
  rw [← he hc hg, ← heq]
  omega

end ComplexGeometry
