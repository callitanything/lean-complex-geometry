module

import ComplexGeometry.LineBundle.Section.Differential.ProductDifferential
public import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# The Wronskian of two sections of a line bundle on a complex curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

namespace LineCocycle

variable {B : Type} {ι : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {L : LineCocycle ℂ B ι}

variable (s t : L.sections)

theorem chartDifferential_coeff {b y : B} (hy : y ∈ (chartAt ℂ b).source)
    {j : ι} (hj : y ∈ L.domain j) :
    chartDifferential ℂ ℂ (L.coeff s.val j) b y 1 =
      transition ℂ y b y * (L.factor (L.indexAt y) j y * sectionDifferential s y 1 +
        s.val y * modelDifferential ℂ ℂ (L.factor (L.indexAt y) j) y 1) := by
  have hc : (preferredToChart hy).symm 1 = transition ℂ y b y := by
    rw [transition,LinearMap.det_ring]
    rfl
  rw [chartDifferential_scalar hy,hc,← modelDifferential_coeff s hj,← smul_eq_mul,← map_smul,
    smul_eq_mul,mul_one]

/-- The Wronskian with the first section differentiated in the positive term. -/
def wronskian : (L.tensor (L.tensor (canonicalLine ℂ B))).sections := by
  refine ⟨fun b ↦ t.val b * sectionDifferential s b 1 - s.val b * sectionDifferential t b 1,
    mem_sections_iff_at_index _ |>.mpr ?_⟩
  intro b
  have hs := L.mem_sections_iff_at_index.mp s.property b
  have ht := L.mem_sections_iff_at_index.mp t.property b
  apply ((ht.mul (contMDiffAt_chartDifferential hs 1)).sub
    (hs.mul (contMDiffAt_chartDifferential ht 1))).congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b),
    (L.domain (L.indexAt b)).isOpen.mem_nhds (L.mem_domain b)] with y hy hj
  let j := L.indexAt b
  change L.factor (L.indexAt y) j y * (L.factor (L.indexAt y) j y * transition ℂ y b y) *
      (t.val y * sectionDifferential s y 1 - s.val y * sectionDifferential t y 1) =
    L.coeff t.val j y * chartDifferential ℂ ℂ (L.coeff s.val j) b y 1 -
      L.coeff s.val j y * chartDifferential ℂ ℂ (L.coeff t.val j) b y 1
  rw [chartDifferential_coeff s hy hj,chartDifferential_coeff t hy hj]
  unfold coeff j
  ring

@[simp] theorem wronskian_apply (b : B) :
    (wronskian s t).val b = t.val b * sectionDifferential s b 1 -
      s.val b * sectionDifferential t b 1 := rfl

end LineCocycle

end ComplexGeometry
