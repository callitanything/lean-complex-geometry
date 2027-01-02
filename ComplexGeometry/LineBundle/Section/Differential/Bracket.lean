module

import ComplexGeometry.Manifold.Product.ProductDifferential
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# The first alternating differential of two line bundle sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}

variable (s t : L.sections)

/-- In a single frame the covector is the first coefficient times the
differential of the second, minus the same expression in reverse order. -/
def sectionBracket (x : X) : E →ₗ[ℂ] ℂ :=
  s.val x • modelDifferential E ℂ (L.coeff t.val (L.indexAt x)) x -
    t.val x • modelDifferential E ℂ (L.coeff s.val (L.indexAt x)) x

private theorem differential_in_frame (s : L.sections) {i : ι} {x : X}
    (hi : x ∈ L.domain i) (v : E) :
    modelDifferential E ℂ (L.coeff s.val i) x v =
      L.factor (L.indexAt x) i x *
        modelDifferential E ℂ (L.coeff s.val (L.indexAt x)) x v +
      s.val x * modelDifferential E ℂ (L.factor (L.indexAt x) i) x v := by
  have hj := L.mem_domain x
  have hu := ((L.domain (L.indexAt x)).isOpen.inter (L.domain i).isOpen).mem_nhds ⟨hj,hi⟩
  have he : L.coeff s.val i =ᶠ[𝓝 x] L.factor (L.indexAt x) i * L.coeff s.val (L.indexAt x) := by
    filter_upwards [hu] with y hy
    exact L.coeff_change _ hy.1 hy.2
  have ha := (L.regular _ _ x ⟨hj,hi⟩).contMDiffAt hu
  have hb := L.mem_sections_iff_at_index.mp s.property x
  trans modelDifferential E ℂ (L.factor (L.indexAt x) i * L.coeff s.val (L.indexAt x)) x v
  · exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  · rw [modelDifferential_mul ha hb, coeff_indexAt]

/-- The derivative of the change of frame cancels. -/
theorem sectionBracket_change {i : ι} {x : X} (hi : x ∈ L.domain i) :
    L.coeff s.val i x • modelDifferential E ℂ (L.coeff t.val i) x -
      L.coeff t.val i x • modelDifferential E ℂ (L.coeff s.val i) x =
      L.factor (L.indexAt x) i x ^ 2 • sectionBracket s t x := by
  ext v
  simp only [sectionBracket,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [differential_in_frame s hi,differential_in_frame t hi]
  unfold coeff
  ring

end ComplexGeometry.LineCocycle
