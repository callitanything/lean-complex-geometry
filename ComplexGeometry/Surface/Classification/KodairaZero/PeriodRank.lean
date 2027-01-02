module

import ComplexGeometry.Surface.Classification.KodairaZero.CurveImage
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.OneForm.Period.LatticePrimitives
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.OneForm.Wedge
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.Curve.Canonical.OneFormSection
import ComplexGeometry.Manifold.OneForm.Period.CurvePullback
import ComplexGeometry.Manifold.OneForm.Period.Descent
import ComplexGeometry.Manifold.OneForm.Period.PeriodCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.PicardGroup

/-!
# Nonvanishing of a wedge of independent period forms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicOneForms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} [DiscreteTopology L] [IsZLattice ℝ L]
  (D : LatticePrimitives E X L) (hi : LinearIndependent ℂ D.forms)

include hm hk hi

/-- A fixed nonzero period form cannot annihilate every period form by
wedging when at least two independent forms are present. -/
theorem LatticePrimitives.exists_wedge_ne_zero_of_kodairaDimension_zero
    (e : Basis (Fin 2) ℂ E) (hj : 2 ≤ Fintype.card J) (i : J) :
    ∃ j, wedge e (D.forms i) (D.forms j) ≠ 0 := by
  by_contra! hz
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let u := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (by simp [hm.dimension, finrank_prod])
  have hc (j : J) := (wedge_eq_zero_iff e (D.forms i) (D.forms j)).mp (hz j)
  obtain ⟨C,t,c,h,hT,hK,hC,hn,p,hp,hs,ho,hf,r,hr,he⟩ :=
    D.exists_period_curve u (hi.ne_zero i) hc
  obtain ⟨A,hA⟩ := D.exists_curve_primitives hp hs ho hr he
  subst r
  have hlow := card_le_curveGenus (D.linearIndependent_of_comp A hp he hi)
  have hu := hm.curveGenus_le_one_of_kodairaDimension_zero hk hp hf
  omega

end ComplexGeometry
