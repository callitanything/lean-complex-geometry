module

import ComplexGeometry.Fibration.LinearSystem.FiberTwist
import ComplexGeometry.Divisor.Structure.SectionIncrement
import ComplexGeometry.Divisor.Structure.RestrictionBound
public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Tensor.Local
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import ComplexGeometry.LineBundle.Picard.Pullback

/-!
# An upper bound by repeated restriction to one regular fiber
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
  [T2Space B] [Nontrivial B] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {ι : Type*} (L : LineCocycle E X ι)
  (hv : finrank ℂ ((((line (point b)).pullback hp).homLine L).cohomology 1) = 0)

include hs e hr hv in
theorem finrank_twist_power_point_le (n : ℕ) :
    finrank ℂ ((((line (point b)).power n).pullback hp).tensor L).sections ≤
      (n + 1) * finrank ℂ L.sections := by
  let H := line (point b)
  let F := H.pullback hp
  obtain ⟨y,hy⟩ := exists_ne b
  obtain ⟨x,rfl⟩ := hs y
  have hd := dense_fiberDivisorSection hp b ⟨x,hy⟩
  have h₀ := finrank_divisorModule_zero_le hd L
  rw [hv,add_zero] at h₀
  induction n with
  | zero =>
    obtain ⟨g⟩ := (picardClass_eq_iff (((H.power (0 : ℕ)).pullback hp).tensor L) L).mp (by
      simp [pullback_power,picardClass_tensor,picardClass_power])
    exact g.sectionsEquivComplex.finrank_eq.le.trans (by simp)
  | succ n ih =>
    let A := H.power (n.succ : ℤ)
    let N := (A.pullback hp).tensor L
    obtain ⟨g⟩ := (picardClass_eq_iff (F.homLine N)
      (((H.power n).pullback hp).tensor L)).mp (by
        simp only [F,N,A,homLine,pullback_power,picardClass_tensor,picardClass_power,
          Nat.cast_succ,zpow_add,zpow_one]
        group)
    have he := finrank_sections_le_add_divisor N hd
    rw [g.sectionsEquivComplex.finrank_eq,finrank_divisorModule_twist_regular hp b e hr L A] at he
    exact he.trans ((Nat.add_le_add ih h₀).trans (by rw [add_mul (n + 1) 1,one_mul]))

end ComplexGeometry.LineCocycle
