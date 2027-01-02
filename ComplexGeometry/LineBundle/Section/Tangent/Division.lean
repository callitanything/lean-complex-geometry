module

public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
import ComplexGeometry.Manifold.VectorField.GluingVelocity

/-!
# Recovering a twisted field from a common scalar divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (R : LineCocycle E X ι) (A : LineCocycle E X κ)
  (s : A.sections) (F : ι → X → E)
  (hg : ∀ i j y, y ∈ R.domain i → y ∈ R.domain j → F j y = (R.factor i j y)⁻¹ • F i y)

include hg in
theorem tangent_quotient_change {x y : X}
    (hr : y ∈ R.domain (R.indexAt x)) (ha : y ∈ A.domain (A.indexAt x))
    (hn : s.val y ≠ 0) {w : E}
    (he : A.coeff s.val (A.indexAt x) y • w = chartVelocity (F (R.indexAt x)) x y) :
    w = (R.tensor A).factor ((R.tensor A).indexAt x) ((R.tensor A).indexAt y) y •
      chartVelocity (fun z ↦ (s.val z)⁻¹ • F (R.indexAt z) z) x y := by
  have hne : A.coeff s.val (A.indexAt x) y ≠ 0 := mt (A.coeff_eq_zero_iff _ ha).mp hn
  have hh := hg _ _ y (R.mem_domain y) hr
  rw [R.factor_inv (R.mem_domain y) hr] at hh
  change w = (R.factor (R.indexAt x) (R.indexAt y) y *
    A.factor (A.indexAt x) (A.indexAt y) y) •
      tangentCoordChange 𝓘(ℂ,E) y x y ((s.val y)⁻¹ • F (R.indexAt y) y)
  rw [← inv_smul_smul₀ hne w, he, chartVelocity, hh, map_smul, map_smul,
    coeff, mul_inv, A.factor_inv (A.mem_domain y) ha,smul_smul,smul_smul]
  congr 1
  ring

omit hg in
theorem tangent_product_of_dense {D : Set X} (hD : Dense D)
    {x : X} {W : X → E} (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x)
    (hf : IsHolomorphicVectorFieldAt (F (R.indexAt x)) x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ D →
      A.coeff s.val (A.indexAt x) y • W y = chartVelocity (F (R.indexAt x)) x y) :
    s.val x • W x = F (R.indexAt x) x := by
  have ha := (A.mem_sections_iff_at_index.mp s.property x).continuousAt
  have hm := tendsto_nhds_unique_of_frequently_eq (ha.smul hw.continuousAt).tendsto
    (ContMDiffAt.continuousAt hf).tendsto
    (((mem_closure_iff_frequently.mp (hD x)).and_eventually he).mono
      (fun y hy ↦ hy.2 hy.1))
  simpa only [Pi.smul_apply',coeff_indexAt,chartVelocity_self] using hm

end ComplexGeometry.LineCocycle
