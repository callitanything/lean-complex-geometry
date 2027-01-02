module

import ComplexGeometry.Surface.OneForm.PeriodAlternative
public import ComplexGeometry.Surface.Classification.GeneralType
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.OneForm.Wedge
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Period alternatives in general type
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem IsSurfaceOfGeneralType.not_isTrivial_canonical_power (h : IsSurfaceOfGeneralType E X)
    {m : ℕ} (hm : 0 < m) : ¬ ((canonicalLine E X).power (m : ℤ)).IsTrivial := by
  have := h.1.hausdorff
  have := h.1.connected
  have := h.1.compact
  intro ht
  have he := kodairaDimension_eq_zero_of_torsion E X hm
    ((isTrivial_canonicalLine_power_iff E X _).mp ht)
  rw [h.2] at he
  norm_num at he

/-- Full periods give either a fibration over a curve of genus exactly
the irregularity or a linear combination with a zero and a nonzero
exterior product. The second alternative retains the local lifts. -/
theorem IsSurfaceOfGeneralType.period_alternative (h : IsSurfaceOfGeneralType E X)
    (e : Basis (Fin 2) ℂ E) {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q) (i : Fin q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = q) ∨
    ∃ (P : Basis (Fin (2 * q)) ℝ (Fin q → ℂ))
        (D : LatticePrimitives E X (Submodule.span ℤ (range P))), LinearIndependent ℂ D.forms ∧
        ∃ (j : Fin q) (a b : ℂ) (γ : holomorphicOneForms E X),
          (∃ x, (a • D.forms i + b • D.forms j).val x = 0) ∧
          holomorphicOneForms.wedge e (a • D.forms i + b • D.forms j) γ ≠ 0 := by
  obtain ⟨b,U,g,α,hU,hg,hl,ha,hi⟩ := exists_independent_period_lifts hq hb
  let D : LatticePrimitives E X (Submodule.span ℤ (range b)) := ⟨U,hU,g,α,hg,hl,ha⟩
  have hK : ¬ ((canonicalLine E X).power 1).IsTrivial := by
    simpa only [Nat.cast_one] using h.not_isTrivial_canonical_power Nat.one_pos
  rcases D.curve_or_zero_combination e hi i (hq.trans (Fintype.card_fin q).symm) hK with
      ⟨C,t,c,hm,hT,hK',hC,hn,p,hp,hs,ho,hf,hg',_⟩ | hc
  · exact Or.inl ⟨C,t,c,hm,hT,hK',hC,hn,p,hp,hs,ho,hf,hg'.trans (Fintype.card_fin q)⟩
  · exact Or.inr ⟨b,D,hi,hc⟩

end ComplexGeometry
