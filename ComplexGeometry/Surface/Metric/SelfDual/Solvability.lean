module

public import TauCeti.Analysis.PDE.SeibergWitten.ASDDeformation.Hodge.Decomposition
public import ComplexGeometry.Surface.Metric.SelfDual.SolutionMetric

/-!
# Solvability on a real four-manifold
-/

@[expose] public noncomputable section

open TauCeti Module Bundle Function Manifold TauCeti.SeibergWitten
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceAnalysis.Hodge
local notation "V" => CoordinateSpace 4
local notation "D" => 𝓘(ℝ,V)
variable {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace 4) M]
    [IsManifold 𝓘(ℝ,CoordinateSpace 4) ∞ M] [T2Space M] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option Elab.async false

theorem solvable_real_four : Solvable V M := by
  intro g o
  let : RiemannianBundle (fun x : M ↦ TangentSpace D x) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle D ∞ V (fun x : M ↦ TangentSpace D x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  intro μ bad
  let c : ℝ := Real.sqrt 2
  have hc : c ≠ 0 := by unfold c; positivity
  let p : SmoothForm.selfDualForms o :=
    ⟨SmoothForm.selfDualPart o μ, SmoothForm.selfDualPart_mem_selfDualForms o (by decide) μ⟩
  have top := (isCompl_range_asdDeformationOperator_prod_harmonicForms o).sup_eq_top
  have go {A : Type} [AddCommGroup A] [Module ℝ A] {P Q : Submodule ℝ A}
      (ht : P ⊔ Q = ⊤) (x : A) : x ∈ P ⊔ Q := by rw [ht]; exact Submodule.mem_top
  have hm := Submodule.mem_sup.mp (go top (0,c • p))
  obtain ⟨a,⟨η,rfl⟩,b,hb,he⟩ := hm
  let β := b.2.val
  have hβ : β ∈ harmonicForms o (show 2+2 = 2+2 from rfl) := hb.2
  have hd := ((mem_harmonicForms_add_one_iff (k:=1) o rfl β).mp hβ).1
  have hs : β.val ∈ RoughForm.selfDualForms o :=
    SmoothForm.coe_mem_selfDualForms_iff.mpr b.2.property
  refine ⟨β,?_,?_,RoughForm.mem_selfDualForms.mp hs⟩
  · intro hzero
    have hb0 : β = 0 := Subtype.ext hzero
    have eq : c • SmoothForm.selfDualPart o (mextDerivₗ D 1 η) + β =
        c • SmoothForm.selfDualPart o μ := by
      have hi := congrArg (fun t ↦ (t.2 : SmoothForm D M ℝ 2)) he
      simpa only [Prod.snd_add,Submodule.coe_add,Submodule.coe_smul_of_tower,
        coe_asdDeformationOperator_apply_snd,c,p,β] using hi
    rw [hb0,add_zero] at eq
    have hv := smul_right_injective _ hc eq
    have eq' := congrArg (fun t : SmoothForm D M ℝ 2 ↦ t.val) hv
    simp only [SmoothForm.coe_selfDualPart,mextDerivₗ_apply] at eq'
    apply bad η
    apply RoughForm.mem_antiSelfDualForms.mp
    rw [←RoughForm.ker_selfDualPart,LinearMap.mem_ker,map_sub,eq',sub_self]
  · simpa only [mextDerivₗ_apply,Submodule.coe_zero] using
      congrArg (fun t : SmoothForm D M ℝ 3 ↦ t.val) hd

end ComplexGeometry.SurfaceAnalysis.Hodge
