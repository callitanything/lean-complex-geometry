module

public import ComplexGeometry.AnalyticSet.Complement.ComplexComplement
import ComplexGeometry.AnalyticSet.Meridian.Local.PuncturedChart
public import ComplexGeometry.AnalyticSet.Period.DiscPeriodTest
import Mathlib.Analysis.Convex.Contractible
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
import ComplexGeometry.Topology.Period.Cocycle.PeriodBoundary

/-!
# Extension of periods across a smooth complex hypersurface
-/

@[expose] public section

open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X E I F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}
  [NormedAddCommGroup F] [NormedSpace ℂ F] {U : Opens X}

/-- In a holomorphic product chart the closed complement is the
coordinate hyperplane. The model of the hyperplane is explicit. -/
abbrev IsSmoothHypersurfaceComplement (C : ModelWithCorners ℂ E I) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens X) : Prop :=
  IsComplexSubmanifoldComplement C ℂ F U

namespace IsSmoothHypersurfaceComplement

variable (h : IsSmoothHypersurfaceComplement C F U)
include h

theorem connectedTrace [LocallyPathConnectedSpace U] : HasConnectedTrace (U : Set X) := by
  apply hasConnectedTrace_of_complement U.isOpen
  intro x hx V hv
  obtain ⟨e, he, hu⟩ := h x hx
  obtain ⟨W, r, ho, hw, hs, hr, j, _⟩ := exists_punctured_chart (U := U) hx e he hu hv
  have : ContractibleSpace (Metric.ball (e x).2 r) := (convex_ball (e x).2 r).contractibleSpace
    ⟨_, Metric.mem_ball_self hr⟩
  exact ⟨W, ho, hw, hs, isPathConnected_iff_pathConnectedSpace.mpr
    (j.surjective.pathConnectedSpace j.continuous)⟩

theorem locallyZero {L : FirstHomology U →+ R} (hp : HasPeriodPotential L)
    (hd : ZeroOnPuncturedDiscs C L) : LocallyZeroPeriod (U : Set X) L := by
  apply hp.locallyZero_of_complement U.isOpen
  intro x hx
  obtain ⟨e, he, hu⟩ := h x hx
  obtain ⟨W, r, ho, hw, _, hr, j, hj⟩ :=
    exists_punctured_chart (U := U) hx e he hu (V := univ) univ_mem
  have : ContractibleSpace (Metric.ball (e x).2 r) := (convex_ball (e x).2 r).contractibleSpace
    ⟨_, Metric.mem_ball_self hr⟩
  exact ⟨W, ho.mem_nhds hw, hd.period_zero j hj⟩

variable [PathConnectedSpace X] [LocallyPathConnectedSpace U]

theorem exists_extension {L : FirstHomology U →+ R} (hp : HasPeriodPotential L)
    (hd : ZeroOnPuncturedDiscs C L) :
    ∃ M : FirstHomology X →+ R, HasPeriodPotential M ∧
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = L :=
  hp.exists_extension h.connectedTrace (h.locallyZero hp hd)

theorem exists_extension_logPeriod [PathConnectedSpace U] (D : UpperAtlas C U) :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = D.logPeriod :=
  h.exists_extension D.hasPeriodPotential D.zeroOnPuncturedDiscs

end IsSmoothHypersurfaceComplement

end ComplexGeometry
