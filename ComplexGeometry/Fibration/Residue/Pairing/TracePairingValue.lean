module

public import ComplexGeometry.Fibration.Residue.Pairing.TraceMultiplier
import ComplexGeometry.Curve.Trace.OpenTraceCoefficient
public import ComplexGeometry.Curve.Trace.OpenDifferentialTrace
public import ComplexGeometry.Fibration.Tube.Section.TubeGerm
import ComplexGeometry.Analysis.PowerResidue.PowerResidueLinear
import ComplexGeometry.Curve.Germ.CurveAtlasOrder

/-!
# Fiber values of the trace pairing with a line multiplier
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti.RiemannSurface

variable {D B : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B} {b : B}

namespace LineCocycle

variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q)
  (hc : IsClosedMap q) (hf : ∀ t, (q ⁻¹' {t}).Finite)
  {ι : Type*} {L : LineCocycle ℂ D ι} (a : L.Hom (canonicalLine ℂ D))

variable [Fintype ↥(q ⁻¹' {b})]

theorem differentialTraceOn_mapOn (A : FiberPowerCharts q b)
    {U : Opens B} (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U))
    (g : ↥(q ⁻¹' {b}) → ℂ → ℂ)
    (hg : ∀ i : ↥(q ⁻¹' {b}), (L.openCoeff v (L.indexAt i.val) ∘ (A.chart i).symm)
      =ᶠ[𝓝 (0 : ℂ)] g i) :
    (differentialTraceOn hq hc hf U (a.mapOn _ v)).val ⟨b,hb⟩ =
      ∑ i : ↥(q ⁻¹' {b}), powerResidue (localMultiplicity q i.val)
        (a.chartFactor i.val (A.chart i) * g i) 0 := by
  let f := Function.extend (Subtype.val : fiberTube hq.continuous U → D) v.val 0
  have he (y : fiberTube hq.continuous U) : f y.val = v.val y :=
    Subtype.val_injective.extend_apply _ _ y
  have hv (y : fiberTube hq.continuous U) :
      (a.val * f) y.val = (a.mapOn _ v).val y := by
    rw [Pi.mul_apply, he, Hom.mapOn_apply]
  rw [differentialTraceOn_center hq hc hf hb _ (a.val * f) hv A]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  apply EventuallyEq.eq_of_nhds
  apply powerResidue_congr (A.pos i)
  have hj := a.formChartCoeff_mul (A.compatible i) (A.mem i) f
  rw [A.center i] at hj
  refine hj.trans (EventuallyEq.mul (EventuallyEq.refl _ _) (EventuallyEq.trans ?_ (hg i)))
  have ht := ((A.chart i).continuousAt_symm ((A.chart i).map_source (A.mem i))).tendsto
  rw [(A.chart i).left_inv (A.mem i), A.center i] at ht
  apply EventuallyEq.comp_tendsto _ ht
  have hi : i.val ∈ fiberTube hq.continuous U :=
    show q i.val ∈ U from (show q i.val = b from i.property).symm ▸ hb
  filter_upwards [(fiberTube hq.continuous U).isOpen.mem_nhds hi] with y hy
  exact (congrArg (fun w ↦ L.factor (L.indexAt y) (L.indexAt i.val) y * w) (he ⟨y,hy⟩)).trans
    (L.openCoeff_apply v _ ⟨y,hy⟩).symm

omit [IsManifold 𝓘(ℂ) ∞ B] [T2Space D] [Fintype ↥(q ⁻¹' {b})] in
theorem analyticAt_openCoeff_powerChart (A : FiberPowerCharts q b)
    {U : Opens B} (hb : b ∈ U) (v : L.sectionsOn (fiberTube hq.continuous U))
    (i : ↥(q ⁻¹' {b})) :
    AnalyticAt ℂ (L.openCoeff v (L.indexAt i.val) ∘ (A.chart i).symm) 0 := by
  rw [← A.center i]
  have hi : i.val ∈ fiberTube hq.continuous U :=
    show q i.val ∈ U from (show q i.val = b from i.property).symm ▸ hb
  exact analyticAt_comp_curveChart (A.compatible i) (A.mem i)
    (L.contMDiffAt_openCoeff v hi (L.mem_domain i.val))

end LineCocycle

end ComplexGeometry
