module

import ComplexGeometry.Manifold.Meromorphic.Pullback
import ComplexGeometry.Curve.LinearSeries.SeparatingPair
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.LineBundle.Meromorphic.ReducedPencil
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A lower bound on algebraic dimension from a surjection onto a compact curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B]

theorem one_le_algebraicDimension_curve [ConnectedSpace B] :
    1 ≤ algebraicDimension ℂ B := by
  let := infinite_curve B
  obtain ⟨b,c,hbc⟩ := exists_pair_ne B
  obtain ⟨L,s,t,hb,hc,ht⟩ := exists_separating_sections_curve hbc
  have ht' : t ≠ 0 := fun h ↦ ht (congrArg (fun v : L.sections ↦ v.val b) h)
  have hd := dense_nonzero ht'
  rw [Cardinal.one_le_iff_ne_zero,ne_eq,algebraicDimension_eq_zero_iff]
  intro hs
  obtain ⟨a,ha⟩ := hs (meromorphicQuotient s t hd)
  have he := (meromorphicQuotient_eq_constant_iff hd a).mp ha.symm
  have he' : s.val b = a * t.val b := congrArg (fun v : L.sections ↦ v.val b) he
  rw [hb] at he'
  have hzero := (mul_eq_zero.mp he'.symm).resolve_right ht
  rw [hzero,zero_smul] at he
  exact hc (congrArg (fun v : L.sections ↦ v.val c) he)

variable {B} {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] {p : X → B}

theorem one_le_algebraicDimension_of_curve_map (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hs : Surjective p) : 1 ≤ algebraicDimension E X := by
  let := hs.connectedSpace hp.continuous
  exact (one_le_algebraicDimension_curve B).trans (algebraicDimension_le_of_surjective hp hs)

end ComplexGeometry
