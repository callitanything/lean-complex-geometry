module

public import ComplexGeometry.Surface.Inoue.Map.Straighten
import ComplexGeometry.Topology.GroupAction.Orbit.ProductOrbit

/-!
# Pulling back the positive Inoue action along a holomorphic parameter
-/

@[expose] public noncomputable section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry.InouePlus

variable (P : InouePlus) {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] {f : B → ℂ}
  (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f)

/-- Include the classifying function in the type to distinguish the actions. -/
def ChangeGroup (_hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ f) : Type := P.FamilyGroup

instance changeGroupInst : Group (P.ChangeGroup hf) := inferInstanceAs (Group P.FamilyGroup)

def changeEquiv : P.ChangeGroup hf ≃* P.FamilyGroup := MulEquiv.refl _

instance changeAction : MulAction (P.ChangeGroup hf) (InouePlane × B) where
  smul g z := ((P.changeEquiv hf g • (z.1, f z.2)).1, z.2)
  one_smul z := by
    change ((P.changeEquiv hf 1 • (z.1, f z.2)).1, z.2) = z
    simp
  mul_smul g h z := by
    change ((P.changeEquiv hf (g * h) • (z.1, f z.2)).1, z.2) = _
    rw [map_mul, mul_smul]
    rfl

theorem change_first (g : P.ChangeGroup hf) (z : InouePlane × B) :
    (g • z).1.val.1 = (P.reference (P.changeEquiv hf g)).val.a * z.1.val.1 +
      (P.reference (P.changeEquiv hf g)).val.b := rfl

theorem change_param (g : P.ChangeGroup hf) (z : InouePlane × B) : (g • z).2 = z.2 := rfl

theorem change_holomorphic (g : P.ChangeGroup hf) :
    ContMDiff (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) ∞
      (fun z : InouePlane × B ↦ g • z) :=
  (contMDiff_fst.comp ((P.holomorphic (P.changeEquiv hf g)).comp
    (contMDiff_fst.prodMk (hf.comp contMDiff_snd)))).prodMk contMDiff_snd

instance changeContinuous : ContinuousConstSMul (P.ChangeGroup hf) (InouePlane × B) :=
  ⟨fun g ↦ (P.change_holomorphic hf g).continuous⟩

theorem straighten_second (z : InouePlane × ℂ) : (P.straighten z).2 = z.2 := rfl

theorem unstraighten_second (z : InouePlane × ℂ) : (P.straighten.symm z).2 = z.2 := rfl

def changeStraighten : InouePlane × B ≃ₜ InouePlane × B where
  toFun z := ((P.straighten (z.1, f z.2)).1, z.2)
  invFun z := ((P.straighten.symm (z.1, f z.2)).1, z.2)
  left_inv z := Prod.ext (congrArg (@Prod.fst InouePlane ℂ) (P.straighten.symm_apply_apply (z.1, f z.2))) rfl
  right_inv z := Prod.ext (congrArg (@Prod.fst InouePlane ℂ) (P.straighten.apply_symm_apply (z.1, f z.2))) rfl
  continuous_toFun := (P.straighten.continuous.comp
    (continuous_fst.prodMk (hf.continuous.comp continuous_snd))).fst.prodMk continuous_snd
  continuous_invFun := (P.straighten.symm.continuous.comp
    (continuous_fst.prodMk (hf.continuous.comp continuous_snd))).fst.prodMk continuous_snd

theorem changeStraighten_smul (g : P.ChangeGroup hf) (z : InouePlane × B) :
    P.changeStraighten hf (g • z) =
      (((P.changeEquiv hf).trans P.reference) g • (P.changeStraighten hf z).1,
        (P.changeStraighten hf z).2) :=
  Prod.ext (congrArg (@Prod.fst InouePlane ℂ) (P.straighten_smul (P.changeEquiv hf g) (z.1, f z.2))) rfl

instance changeFree : IsCancelSMul (P.ChangeGroup hf) (InouePlane × B) :=
  (product_orbit_of_conjugacy _ _ (P.changeStraighten_smul hf)).1

instance changeProper : ProperlyDiscontinuousSMul (P.ChangeGroup hf) (InouePlane × B) :=
  (product_orbit_of_conjugacy _ _ (P.changeStraighten_smul hf)).2.1

abbrev Pullback := MulAction.orbitRel.Quotient (P.ChangeGroup hf) (InouePlane × B)

abbrev coverMap : InouePlane × B → P.Pullback hf := orbitProjection (P.ChangeGroup hf)

def pullbackTrivialization : P.Pullback hf ≃ₜ P.d.Surface × B :=
  (product_orbit_of_conjugacy _ _ (P.changeStraighten_smul hf)).2.2.choose

theorem pullbackTrivialization_cover (z : InouePlane × B) :
    P.pullbackTrivialization hf (P.coverMap hf z) =
      (P.d.proj (P.straighten (z.1, f z.2)).1, z.2) :=
  (product_orbit_of_conjugacy _ _ (P.changeStraighten_smul hf)).2.2.choose_spec z

end ComplexGeometry.InouePlus
