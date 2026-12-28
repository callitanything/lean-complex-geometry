module

public import ComplexGeometry.Surface.Inoue.Map.Parameter
public import ComplexGeometry.Manifold.Product.ProductCharts

/-!
# A holomorphic action on the product with the parameter line
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.InouePlus

open InouePlane UpperAffine

variable (P : InouePlus)

/-- The acting group on the total space, with its parameter-dependent action. -/
def FamilyGroup : Type := P.d.extension.group

instance instGroup : Group P.FamilyGroup := inferInstanceAs (Group P.d.extension.group)

def reference : P.FamilyGroup ≃* P.d.extension.group := MulEquiv.refl _

instance familyAction : MulAction P.FamilyGroup (InouePlane × ℂ) where
  smul g z := (P.deform z.2 (P.reference g) • z.1, z.2)
  one_smul z := by
    change (P.deform z.2 (P.reference 1) • z.1, z.2) = z
    simp
  mul_smul g h z := by
    change (P.deform z.2 (P.reference (g * h)) • z.1, z.2) =
      (P.deform z.2 (P.reference g) • P.deform z.2 (P.reference h) • z.1, z.2)
    simp [mul_smul]

theorem smul_def (g : P.FamilyGroup) (x : InouePlane) (u : ℂ) :
    g • (x, u) = (P.deform u (P.reference g) • x, u) := rfl

theorem smul_first (g : P.FamilyGroup) (x : InouePlane) (u : ℂ) :
    (g • (x, u)).1.val.1 =
      (P.reference g).val.a * x.val.1 + (P.reference g).val.b := rfl

theorem smul_second (g : P.FamilyGroup) (x : InouePlane) (u : ℂ) :
    (g • (x, u)).1.val.2 =
      (P.reference g • x).val.2 + P.degree (P.reference g) * (u - P.d.t) := by
  change (P.deform u (P.reference g) • x).val.2 = ((P.reference g).val • x).val.2 + _
  simp [val_smul, deform, affine, AffineFibreMap.apply, add_assoc]

theorem smul_param (g : P.FamilyGroup) (z : InouePlane × ℂ) : (g • z).2 = z.2 := rfl

theorem holomorphic (g : P.FamilyGroup) :
    ContMDiff (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) ∞
      (fun z : InouePlane × ℂ ↦ g • z) := by
  have h : ContMDiff (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun z : InouePlane × ℂ ↦ (P.reference g • z.1).val) :=
    contMDiff_subtypeVal.comp ((holomorphic_smul (P.reference g).val).comp contMDiff_fst)
  have h₁ : ContMDiff (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, ℂ × ℂ) ∞
      (fun z : InouePlane × ℂ ↦ (g • z).1) := by
    apply (ContMDiff.subtypeVal_comp_iff inoueDomain _).mp
    have he : (fun z : InouePlane × ℂ ↦ (g • z).1.val) =
        fun z ↦ ((P.reference g • z.1).val.1,
          (P.reference g • z.1).val.2 + P.degree (P.reference g) * (z.2 - P.d.t)) := by
      funext z
      exact Prod.ext rfl (P.smul_second g z.1 z.2)
    change ContMDiff _ _ _ (fun z : InouePlane × ℂ ↦ (g • z).1.val)
    rw [he]
    exact (contDiff_fst.contMDiff.comp h).prodMk_space ((contDiff_snd.contMDiff.comp h).add
      (contMDiff_const.mul (contMDiff_snd.sub contMDiff_const)))
  exact h₁.prodMk contMDiff_snd

scoped instance familyPlaneCharted {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] :
    ChartedSpace ((ℂ × ℂ) × ℂ) (InouePlane × B) :=
  prodChartedSpace (ℂ × ℂ) InouePlane ℂ B

scoped instance familyPlaneManifold {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ, ℂ) ∞ B] :
    IsManifold 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ (InouePlane × B) := by
  rw [modelWithCornersSelf_prod]
  exact inferInstanceAs (IsManifold (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) ∞ (InouePlane × B))

scoped instance familyHolomorphic : ContMDiffConstSMul 𝓘(ℂ, (ℂ × ℂ) × ℂ) ∞ P.FamilyGroup (InouePlane × ℂ) := by
  rw [modelWithCornersSelf_prod]
  exact ⟨P.holomorphic⟩

end ComplexGeometry.InouePlus
