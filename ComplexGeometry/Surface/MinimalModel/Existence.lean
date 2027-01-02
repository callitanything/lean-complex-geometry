module

public import ComplexGeometry.Surface.MinimalModel.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Contraction.Descent.Decrease
import ComplexGeometry.Surface.Contraction.Exceptional
import ComplexGeometry.Surface.Contraction.Manifold
import Mathlib.RingTheory.PicardGroup

/-!
# Every compact complex surface admits a minimal model

Reduce the second Betti number at each nonminimal step. The induction
also works for disconnected surfaces, including the empty surface.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]

theorem exists_pointBlowdown_of_not_minimal (hd : Module.finrank ℂ E = 2)
    (h : ¬ IsMinimalSurface E X) :
    ∃ (i : RiemannSphere → X) (e : E ≃L[ℂ] ℂ × ℂ), Nonempty (Contraction e i) := by
  have hp : ¬ ∀ i : RiemannSphere → X, ¬ IsExceptionalCurveOfFirstKind E i :=
    fun hn ↦ h ⟨inferInstance,hd,hn⟩
  obtain ⟨i,hi⟩ := not_forall.mp hp
  let := Module.finite_of_finrank_pos (R := ℂ) (M := E) (by omega)
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Module.finrank_prod,hd])
  exact ⟨i,e,(Contraction.nonempty_iff e).mpr (not_not.mp hi)⟩

/-- Existence of a minimal model by contractions of curves of the first kind. -/
theorem nonempty_minimalModel [CompactSpace X] (hd : Module.finrank ℂ E = 2) :
    Nonempty (MinimalModel E X) := by
  suffices h : ∀ n : ℕ, ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
      [CompactSpace Y], (bettiNumber Y 2).toNat < n → Nonempty (MinimalModel E Y) from
    h _ X (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero =>
    intro Y _ _ _ _ _ hn
    exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    intro Y _ _ _ _ _ hn
    by_cases hm : IsMinimalSurface E Y
    · exact ⟨MinimalModel.of_minimal hm⟩
    obtain ⟨i,e,⟨D⟩⟩ := exists_pointBlowdown_of_not_minimal hd hm
    have ht := D.decreases
    obtain ⟨N⟩ := ih D.Space (by omega)
    exact ⟨N.precompose D.isPointBlowdown⟩

end ComplexGeometry
