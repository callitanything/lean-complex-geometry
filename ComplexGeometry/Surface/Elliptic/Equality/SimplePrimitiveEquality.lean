module

import ComplexGeometry.Surface.Elliptic.LocalProduct.PeriodHomothety
import ComplexGeometry.Surface.Elliptic.Equality.SmoothPrimitiveFromPeriods
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity
import ComplexGeometry.Manifold.Flow.Global.FiberFlowAction
import ComplexGeometry.Surface.Elliptic.Discriminant.RegularDiscriminant

/-!
# Transversality of the primitive fiber in the equality case
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hχ : structureEulerChar E X = 0)

include hm hχ

/-- Equality excludes both a singular reduced support and multiplicities
remaining after the common geometric multiplicity has been removed. -/
theorem isDefiningSection_of_euler_eq_zero (b : B) :
    IsDefiningSection (primitiveFiberSection f.holomorphic f.surjective b) (p ⁻¹' {b}) := by
  obtain ⟨D⟩ := f.nonempty_periodData hm
  obtain ⟨i,c,hi⟩ := D.exists_flowDomain
  obtain ⟨hd,hl⟩ := D.lattice hi
  let j := D.R.indexAt b
  have hj : b ∈ D.R.domain j := D.R.mem_domain b
  obtain ⟨a,ha⟩ := D.exists_period_scale hχ hi hj
  have hnorm := ha.self_of_nhds.1.continuousAt.norm
  have hb : ∀ᶠ z in 𝓝 b, ‖a z‖ < ‖a b‖ + 1 :=
    hnorm.eventually (gt_mem_nhds (lt_add_one _))
  apply isDefiningSection_primitiveFiber_of_periods f.holomorphic f.surjective
    D.R D.U D.correction D.e hj (timePeriods p (D.flow i) c) (M := ‖a b‖ + 1)
  filter_upwards [ha,hb] with z hz hbound
  intro hreg x hx
  have hz' : z ∈ verticalFlowDomain f.holomorphic D.R D.e j :=
    ⟨hz.2.2.1,(mem_regularValueOpen _ _ _ _).mpr hreg⟩
  have hx' : p x ∈ verticalFlowDomain f.holomorphic D.R D.e j := hx ▸ hz'
  refine ⟨fun w ↦ D.flow j w x,a z,(D.entire j).trajectory hx',
    (D.entire j).initial hx',hz.2.1,hbound.le,fun v hv ↦ ?_⟩
  exact mem_timePeriods.mp ((hz.2.2.2 hz' v).mpr hv) x hx

end ComplexGeometry.IsEllipticFibration
