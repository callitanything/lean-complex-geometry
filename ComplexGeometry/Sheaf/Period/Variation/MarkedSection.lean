module

import ComplexGeometry.Sheaf.Period.Variation.TubeSection
import ComplexGeometry.Topology.FiberBundle.Transport.MarkedTubes
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic
public import ComplexGeometry.Topology.Cohomology.Rational.RationalPullback
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart
import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# One section realizing a marked class throughout a parameter neighborhood
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module DirectImage

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  [SecondCountableTopology X]
  {F : Type} [TopologicalSpace F] {u : ℂ → B} (hu : Continuous u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)
  {U : Opens B} {t : ℂ} (ht : u t ∈ U)

include hpr hu he ht in
set_option backward.isDefEq.respectTransparency false in
theorem exists_section_of_marked_class {Y : Type} [TopologicalSpace Y]
    [ContractibleSpace ↥U]
    (w : FiberProductChart (⟨p,hp.continuous⟩ : C(X,B)) (U : Set B) Y)
    (x : RationalCohomology F 1) :
    ∃ v : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U,
      ∀ᶠ s in 𝓝 t, ∀ (hs : u s ∈ U) [ChartedSpace ℂ ↥(p ⁻¹' {u s})]
        [ParacompactSpace ↥(p ⁻¹' {u s})]
        (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (Subtype.val : ↥(p ⁻¹' {u s}) → X)),
        (holomorphicFirstGerm hp hi (b := u s) (fun z ↦ z.property)).app hs v =
          rationalToHolomorphic ℂ ↥(p ⁻¹' {u s}) 1
            (RationalCohomology.pullback (e s).symm.toContinuousMap 1 x) := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let : StronglyLocallyContractibleSpace X := stronglyLocallyContractible_of_real_model E X
  obtain ⟨α,hα⟩ := exists_marked_tube_class (p := (⟨p,hp.continuous⟩ : C(X,B))) hu e he ht w x
  obtain ⟨v,hv⟩ := exists_section_of_tube_class hp hpr (U := U) α
  refine ⟨v, ?_⟩
  filter_upwards [hα] with s hs
  intro h _ _ hi
  exact (hv (u s) h hi).trans (congrArg (rationalToHolomorphic ℂ ↥(p ⁻¹' {u s}) 1) (hs h))

end ComplexGeometry
