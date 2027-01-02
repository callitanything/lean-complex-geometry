module

import ComplexGeometry.AnalyticSet.Meridian.Kernel.HypersurfaceKernel
import ComplexGeometry.Divisor.Meridian.MeridianLifts
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.EMetricSpace.Paracompact
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
import ComplexGeometry.Divisor.Component.ComponentLocus

/-!
# A simultaneous holomorphic lift of rational classes on a complement
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M} {V : Opens M}

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E Z) (hv : ∀ x, x ∈ V ↔ x ∉ Z)

include h hv

variable [ConnectedSpace M] [T2Space M] [CompactSpace M] (hb : bettiNumber M 2 = 0)
include hb
variable (hb₁ : firstBettiNumber M = 0)
include hb₁

theorem exists_lift_rationalToHolomorphic [ParacompactSpace V] (a : RationalCohomology V 1) :
    ∃ y : holomorphicCohomology E M 1,
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := V)) 1 y =
        rationalToHolomorphic E V 1 a := by
  classical
  have hk : IsCompact Z := h.isAnalyticSubset.isClosed.isCompact
  let : Finite (analyticComponents E Z) := (h.finite_analyticComponents hk).to_subtype
  let : Fintype (analyticComponents E Z) := Fintype.ofFinite _
  let D := h.nonempty_componentSections.some
  exact LineCocycle.exists_lift_rationalToHolomorphic (D.nonzero hv)
    (h.nonempty_complement hv) D.connected (D.subset_closure hv) hb hb₁ a

/-- One lift works simultaneously for all holomorphic maps into the complement. -/
theorem exists_lift_on_maps (a : RationalCohomology V 1) :
    ∃ y : holomorphicCohomology E M 1,
      ∀ {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
        [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [ParacompactSpace N]
        {f : N → V} (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f),
        holomorphicCohomologyPullback ((contMDiff_subtypeVal (U := V)).comp hf) 1 y =
          rationalToHolomorphic F N 1
            (TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) 1 a) := by
  classical
  let : SecondCountableTopology E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm :
      E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)).toHomeomorph.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let : ParacompactSpace V := inferInstance
  obtain ⟨y, hy⟩ := h.exists_lift_rationalToHolomorphic hv hb hb₁ a
  refine ⟨y, ?_⟩
  intro F N _ _ _ _ _ _ f hf
  rw [holomorphicCohomologyPullback_comp (contMDiff_subtypeVal (U := V)) hf y, hy]
  exact (rationalToHolomorphic_pullback hf a).symm

end IsAnalyticHypersurface

end ComplexGeometry
