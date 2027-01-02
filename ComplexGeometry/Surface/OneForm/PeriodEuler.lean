module

import ComplexGeometry.Surface.OneForm.GeneralTypePeriods
import ComplexGeometry.Surface.OneForm.PeriodTangent
import ComplexGeometry.Surface.Fibration.Ramification.EulerBound
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Surface.OneForm.Wedge
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Surface.Intersection.Twisted.EulerBound

/-!
# The Euler inequality from period coordinates
-/

@[expose] public noncomputable section

open Function Module Set TauCeti
open scoped ContDiff Manifold

namespace ComplexGeometry

open scoped ENat TauCeti.ComplexManifold

section

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [IsZLattice ℝ L]

theorem LatticePrimitives.eulerChar_lower_bound_of_wedge_zero
    (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0)
    (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    4 * (Fintype.card J : ℤ) - 4 ≤ eulerChar X := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  obtain ⟨ι,T,V,hV,hf,ht⟩ := D.exists_tangent_test_of_wedge_zero e hi i hz hm h
  exact ht.trans (T.twisted_euler_bound hm.dimension V hV hf).1

end

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

theorem IsMinimalSurface.period_euler_alternative (hm : IsMinimalSurface E X)
    (h : IsSurfaceOfGeneralType E X) (e : Basis (Fin 2) ℂ E)
    {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q) (i : Fin q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    4 * (q : ℤ) - 4 ≤ eulerChar X ∨
    ∃ (P : Basis (Fin (2 * q)) ℝ (Fin q → ℂ))
        (D : LatticePrimitives E X (Submodule.span ℤ (range P))), LinearIndependent ℂ D.forms ∧
        ∃ (j : Fin q) (a b : ℂ) (γ : holomorphicOneForms E X),
          (∃ x, (a • D.forms i + b • D.forms j).val x = 0) ∧
          holomorphicOneForms.wedge e (a • D.forms i + b • D.forms j) γ ≠ 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rcases h.period_alternative e hq i hb with
      ⟨C,t,c,hc,hT,hK,hC,hn,p,hp,hs,_,_,hg⟩ | hw
  · have hl := hm.eulerChar_ge_of_positive_base_genus hp hs h
      (by rw [hg]; exact lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)
    rw [hg] at hl
    exact Or.inl hl
  · exact Or.inr hw

end ComplexGeometry
