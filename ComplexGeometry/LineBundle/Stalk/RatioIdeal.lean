module

public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.LineBundle.Section.Ratio
public import ComplexGeometry.LineBundle.Section.Identity

/-!
# The equation of a level of a section ratio
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module holomorphicGerms

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {ι : Type*}
  {L : LineCocycle E M ι} {s t : L.sections} {x : M}

theorem sectionGerm_sub_smul_eq (t : L.sections) (hs : s.val x ≠ 0) (c : ℂ) :
    sectionGerm (t - c • s) x =
      sectionGerm s x * ofFun ((L.contMDiffAt_div t s hs).sub (contMDiffAt_const (c := c))) := by
  apply (ofFun_eq_iff _ ((L.mem_sections_iff_at_index.mp s.property x).mul
    ((L.contMDiffAt_div t s hs).sub (contMDiffAt_const (c := c))))).mpr
  filter_upwards [(isOpen_nonzero s).mem_nhds hs] with y hy
  change s.val y ≠ 0 at hy
  change L.factor (L.indexAt y) (L.indexAt x) y * (t.val y - c * s.val y) =
    L.factor (L.indexAt y) (L.indexAt x) y * s.val y * (t.val y / s.val y - c)
  field_simp

theorem span_sectionGerm_sub_smul (t : L.sections) (hs : s.val x ≠ 0) (c : ℂ) :
    Ideal.span {sectionGerm (t - c • s) x} =
      Ideal.span {ofFun ((L.contMDiffAt_div t s hs).sub (contMDiffAt_const (c := c)))} := by
  rw [sectionGerm_sub_smul_eq t hs]
  exact Ideal.span_singleton_mul_left_unit ((isUnit_iff _).mpr
    (by rw [value_sectionGerm]; exact hs)) _

end ComplexGeometry.LineCocycle
