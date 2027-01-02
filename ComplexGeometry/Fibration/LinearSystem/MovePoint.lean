module

import ComplexGeometry.Fibration.LinearSystem.FiberMember
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Divisor.Equation.SumCancellation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Moving the extra fiber to another point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [ConnectedSpace B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {ι : Type*} (L : LineCocycle E X ι)
  (hv : finrank ℂ ((((line (point b)).pullback hp).homLine L).cohomology 1) = 0)
  (hg : curveGenus B = 1)

include hs e hr hv hg in
theorem exists_divisible_by_fiber_of_move {c : B} (hc : c ≠ b)
    (hu : 0 < finrank ℂ (((line (point c)).pullback hp).homLine (((line (point b)).pullback hp).tensor L)).sections) :
    ∃ (c : B) (u : L.sections), u ≠ 0 ∧ DividesSection (fiberDivisorSection hp c) u := by
  let N := ((line (point b)).pullback hp).tensor L
  let F := (line (point c)).pullback hp
  have := (F.homLine N).finiteDimensional_sections
  have : Nontrivial (F.homLine N).sections := finrank_pos_iff.mp hu
  obtain ⟨a,ha⟩ := exists_ne (0 : (F.homLine N).sections)
  let t : N.sections := Hom.mapSections a (fiberDivisorSection hp c)
  obtain ⟨x,hx⟩ := hs b
  have hd := dense_fiberDivisorSection hp c ⟨x,hx.trans_ne hc.symm⟩
  have ht : t ≠ 0 := by
    intro hz
    apply ha
    refine eq_hom_of_mapSections_eq hd (hz.trans ?_)
    apply Subtype.ext
    funext y
    exact (zero_mul _).symm
  by_cases he : ∃ v : L.sections, ((line (point b)).pullback hp).tensorSections L
      (fiberDivisorSection hp b) v = t
  · obtain ⟨v,hv⟩ := he
    have hn : v ≠ 0 := by
      intro h0
      rw [h0,map_zero] at hv
      exact ht hv.symm
    refine ⟨c,v,hn,DividesSection.of_tensor_away (u := fiberDivisorSection hp b) hd ?_ ?_⟩
    · intro y hy
      rw [fiberDivisorSection_zero_iff] at hy
      exact fun h' ↦ hc (hy.symm.trans ((fiberDivisorSection_zero_iff hp b y).mp h'))
    · exact ⟨a,hv.symm⟩
  exact exists_divisible_by_fiber_of_extra hp hs b e hr L hv hg (t := t) (not_exists.mp he)

end ComplexGeometry.LineCocycle
