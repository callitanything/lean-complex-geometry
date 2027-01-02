module

import ComplexGeometry.AnalyticSet.Meridian.Local.MeridianDeformation
import ComplexGeometry.Topology.Period.Cocycle.ProductPeriod
public import ComplexGeometry.AnalyticSet.Meridian.Local.Basic
public import ComplexGeometry.Topology.Period.Path.LocalPeriodTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A single transverse slice tests all local periods in a product
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open UpperDisc

variable {X : Type} [TopologicalSpace X] {B : Type*} [TopologicalSpace B]
  {U : Opens X} {R : Type*} [AddCommGroup R] {L : FirstHomology U →+ R}

/-- A product neighborhood along the missing locus. Every missing point
in the patch is the center of at least one slice. -/
structure MeridianBox (U : Opens X) (B : Type*) [TopologicalSpace B] where
  patch : Opens X
  chart : disc × B ≃ₜ ((Subtype.val : U → X) ⁻¹' (patch : Set X))
  center : ∀ x ∈ patch, x ∉ U → ∃ b : B,
    Tendsto (fun t : disc ↦ (chart (t, b)).val.val)
      (comap (Subtype.val : disc → ℂ) (𝓝 0)) (𝓝 x)

namespace MeridianBox

variable (e : MeridianBox U B)

def slice (b : B) : C(disc, U) :=
  ⟨fun z ↦ (e.chart (z, b)).val,
    continuous_subtypeVal.comp (e.chart.continuous.comp (continuous_id.prodMk continuous_const))⟩

variable [SimplyConnectedSpace B]

theorem meridian_eq (b c : B) : meridian (e.slice b) = meridian (e.slice c) := by
  let f : C(disc × B, U) := ⟨fun z ↦ (e.chart z).val,
    continuous_subtypeVal.comp e.chart.continuous⟩
  exact meridian_eq_of_family f b c

theorem locallyZero_of_meridian {b : B} (h : L (meridian (e.slice b)) = 0)
    {x : X} (hx : x ∈ e.patch) : LocallyZeroPeriodAt (U : Set X) L x := by
  unfold LocallyZeroPeriodAt
  refine ⟨e.patch, e.patch.isOpen.mem_nhds hx, ?_⟩
  intro z γ hγ
  apply period_zero_of_product e.chart L _ z γ hγ
  intro c
  change ∀ y, ∀ α, L (hurewicz ((e.slice c) y)
    (FundamentalGroup.map (e.slice c) y α)).toAdd = 0
  apply (zero_iff_meridian L (e.slice c)).mpr
  rw [e.meridian_eq c b]
  exact h

theorem locallyZero_iff {x : X} (hx : x ∈ e.patch) (hn : x ∉ U) (b : B) :
    LocallyZeroPeriodAt (U : Set X) L x ↔ L (meridian (e.slice b)) = 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := e.center x hx hn
    rw [← e.meridian_eq c b]
    exact period_meridian_eq_zero h (e.slice c) hc
  · exact fun h ↦ e.locallyZero_of_meridian h hx

end MeridianBox

end ComplexGeometry
