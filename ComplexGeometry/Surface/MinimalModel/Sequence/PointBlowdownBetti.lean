module

public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
import ComplexGeometry.Surface.Contraction.Descent.Decrease
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
import ComplexGeometry.Topology.PointReplacement.IntegralCollapse
import Mathlib.RingTheory.PicardGroup

/-!
# Betti numbers for arbitrary point blow-downs
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

variable {E : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]

omit [ChartedSpace E X] [ChartedSpace E Y] in
theorem bettiNumber_eq_of_homeomorph (φ : X ≃ₜ Y) (n : ℕ) :
    bettiNumber X n = bettiNumber Y n :=
  bettiNumber_eq_of_equiv X (n := n)
    (LinearEquiv.ofBijective _ (Singular.bijective_map_homeomorph φ n)).toAddEquiv

variable [T2Space Y] [IsManifold 𝓘(ℂ,E) ∞ Y]

theorem PointBlowup.bettiNumbers [CompactSpace Y] (e : E ≃L[ℂ] ℂ × ℂ) (a : Y) :
    firstBettiNumber (PointBlowup e a) = firstBettiNumber Y ∧
    bettiNumber (PointBlowup e a) 2 = bettiNumber Y 2 + 1 := by
  let := e.symm.toLinearEquiv.finiteDimensional
  obtain ⟨D⟩ := Contraction.of_exceptional e (isExceptionalCurveOfFirstKind e a)
  obtain ⟨φ,_,_⟩ := existsUnique_contractionEquiv e a D
  exact ⟨D.compact_firstBettiNumber.trans (bettiNumber_eq_of_homeomorph φ.toHomeomorph 1),
    D.compact_bettiNumber_two.trans (congrArg (· + 1)
      (bettiNumber_eq_of_homeomorph φ.toHomeomorph 2))⟩

/-- A point blow-down with compact source and Hausdorff complex-manifold target preserves
the first Betti number and lowers the second by one. The spaces are in `Type` as required
by the Betti number comparison. -/
theorem IsPointBlowdown.bettiNumbers [CompactSpace X] {p : X → Y} (hp : IsPointBlowdown E p) :
    firstBettiNumber X = firstBettiNumber Y ∧ bettiNumber X 2 = bettiNumber Y 2 + 1 := by
  have hm := hp.isModificationOffFinite
  let := hm.surjective.compactSpace hm.holomorphic.continuous
  obtain ⟨e,a,φ,_⟩ := hp
  obtain ⟨h₁,h₂⟩ := PointBlowup.bettiNumbers e a
  exact ⟨(bettiNumber_eq_of_homeomorph φ.toHomeomorph 1).trans h₁,
    (bettiNumber_eq_of_homeomorph φ.toHomeomorph 2).trans h₂⟩

end ComplexGeometry
