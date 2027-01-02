module

import ComplexGeometry.Surface.OneForm.Divisor.EulerTest
import ComplexGeometry.Surface.Intersection.Twisted.EulerBound
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.OneForm.Wedge
public import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# The Euler inequality for divisors of holomorphic one-forms
-/

@[expose] public noncomputable section

open Module TauCeti ComplexGeometry.LineCocycle
open scoped ContDiff Manifold

namespace ComplexGeometry.holomorphicOneForms

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {α β : holomorphicOneForms E X}

/-- A nonzero exterior product bounds the divisor of the first form.
Equality in the Euler inequality excludes residual zeros. -/
theorem exists_divisor_euler_bound (d : finrank ℂ E = 2) (b : Basis (Fin 2) ℂ E)
    (h : wedge b α β ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), s ≠ 0 ∧
      (∀ x, s.val x = 0 → α.val x = 0) ∧
      DividesSection (K := (canonicalLine E X).power 1) s (wedge b α β) ∧
      ((canonicalLine E X).intersectionNumber d D - D.intersectionNumber d D) ≤ eulerChar X ∧
      (((canonicalLine E X).intersectionNumber d D - D.intersectionNumber d D) = eulerChar X →
        ∀ x, α.val x = 0 ↔ s.val x = 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨ι,D,s,hs,hz,hw,V,hV,hf,he,hα⟩ := exists_divisor_tangent_map d b h
  let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
  obtain ⟨h₁,h₂⟩ := L.twisted_euler_bound d V hV hf
  rw [he] at h₁ h₂
  refine ⟨ι,D,s,hs,hz,hw,h₁,fun hE x ↦ ?_⟩
  exact (hα x).trans (or_iff_left (h₂.mp hE x))

end ComplexGeometry.holomorphicOneForms
