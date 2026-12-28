module

public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame

/-!
# Reading a coefficient in a local module frame
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W : Opens X} {s : onOpen N U}

def IsFrame.coeff (hs : IsFrame N s) (i : V ≤ U) :
    onOpen N V ≃ₗ[HolomorphicFunction E V] HolomorphicFunction E V :=
  (LinearEquiv.ofBijective
    (show HolomorphicFunction E V →ₗ[HolomorphicFunction E V] onOpen N V from
      { toFun := fun g ↦ g • HolomorphicModule.restrict N i s
        map_add' := fun _ _ ↦ add_smul _ _ _
        map_smul' := fun _ _ ↦ mul_smul _ _ _ })
    (hs i)).symm

variable (hs : IsFrame N s) (i : V ≤ U)

@[simp] theorem IsFrame.coeff_symm (g : HolomorphicFunction E V) :
    (hs.coeff i).symm g = g • HolomorphicModule.restrict N i s := rfl

@[simp] theorem IsFrame.coeff_smul (g : HolomorphicFunction E V) :
    hs.coeff i (g • HolomorphicModule.restrict N i s) = g :=
  (hs.coeff i).apply_symm_apply g

@[simp] theorem IsFrame.coeff_smul_frame (v : onOpen N V) :
    hs.coeff i v • HolomorphicModule.restrict N i s = v :=
  (hs.coeff i).symm_apply_apply v

@[simp] theorem IsFrame.coeff_frame : hs.coeff i (HolomorphicModule.restrict N i s) = 1 := by
  simpa only [one_smul] using hs.coeff_smul i 1

theorem IsFrame.coeff_restrict (j : W ≤ V) (v : onOpen N V) :
    hs.coeff (j.trans i) (HolomorphicModule.restrict N j v) = holomorphicRestrict j (hs.coeff i v) := by
  apply (hs.coeff (j.trans i)).symm.injective
  rw [LinearEquiv.symm_apply_apply, IsFrame.coeff_symm]
  have he := (HolomorphicModule.restrict N j).map_smulₛₗ (hs.coeff i v)
    (HolomorphicModule.restrict N i s)
  rw [hs.coeff_smul_frame, restrict_restrict] at he
  exact he

theorem IsFrame.coeff_change {Z : Opens X} {t : onOpen N Z} (ht : IsFrame N t)
    (j : V ≤ Z) (v : onOpen N V) :
    ht.coeff j v = ht.coeff j (HolomorphicModule.restrict N i s) * hs.coeff i v := by
  rw [mul_comm]
  conv_lhs => rw [← hs.coeff_smul_frame i v]
  exact map_smul (ht.coeff j) _ _

end ComplexGeometry.HolomorphicModule
