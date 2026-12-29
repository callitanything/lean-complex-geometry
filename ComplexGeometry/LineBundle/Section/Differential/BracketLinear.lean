module

public import ComplexGeometry.LineBundle.Section.Differential.Bracket

/-!
# Linearity of the alternating differential in the second section
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}

variable (s t u : L.sections) (x : X)

theorem sectionBracket_add :
    sectionBracket s (t + u) x = sectionBracket s t x + sectionBracket s u x := by
  have ht := (L.mem_sections_iff_at_index.mp t.property x).mdifferentiableAt (by simp)
  have hu := (L.mem_sections_iff_at_index.mp u.property x).mdifferentiableAt (by simp)
  have hd : modelDifferential E ℂ (L.coeff (t + u).val (L.indexAt x)) x =
      modelDifferential E ℂ (L.coeff t.val (L.indexAt x)) x +
        modelDifferential E ℂ (L.coeff u.val (L.indexAt x)) x := by
    have he : L.coeff (t + u).val (L.indexAt x) =
        L.coeff t.val (L.indexAt x) + L.coeff u.val (L.indexAt x) := by
      funext z
      simp [coeff,mul_add]
    rw [he]
    exact congrArg ContinuousLinearMap.toLinearMap (ht.hasMFDerivAt.add hu.hasMFDerivAt).mfderiv
  ext v
  simp only [sectionBracket,hd]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,Submodule.coe_add,Pi.add_apply]
  ring

theorem sectionBracket_smul (c : ℂ) :
    sectionBracket s (c • t) x = c • sectionBracket s t x := by
  have ht := (L.mem_sections_iff_at_index.mp t.property x).mdifferentiableAt (by simp)
  have hd : modelDifferential E ℂ (L.coeff (c • t).val (L.indexAt x)) x =
      c • modelDifferential E ℂ (L.coeff t.val (L.indexAt x)) x := by
    have he : L.coeff (c • t).val (L.indexAt x) = c • L.coeff t.val (L.indexAt x) := by
      funext z
      simp [coeff,mul_left_comm]
    rw [he]
    exact congrArg ContinuousLinearMap.toLinearMap (ht.hasMFDerivAt.const_smul c).mfderiv
  ext v
  simp only [sectionBracket,hd]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,Submodule.coe_smul_of_tower,Pi.smul_apply]
  ring

end ComplexGeometry.LineCocycle
