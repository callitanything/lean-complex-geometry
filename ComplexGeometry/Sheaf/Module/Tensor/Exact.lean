module

public import ComplexGeometry.Sheaf.Module.Coordinates.TupleRestriction
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import ComplexGeometry.Sheaf.Module.Tensor.Maps
public import ANNS.ChapterII.InternalHomCover
public import ANNS.ChapterII.TensorStalkCriterion
public import Mathlib.RingTheory.Flat.Equalizer

/-!
# Exactness of the tensor product with a module

The tensor product with a fixed module is a functor in the other factor.
`IsTensorExact` says that this functor is exact. It holds for modules with
local frames of fixed rank and for the structure sheaf. A short exact sequence
whose last term has this property stays exact after every tensor product.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff
open ANNS.ChapterII.Ringed

namespace ComplexGeometry

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
variable (A : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {r : ℕ}

/-- The tensor product with `A` on the left. -/
def moduleTensorLeft : SheafOfModules.{0} (holomorphicStructureSheaf E X) ⥤
    SheafOfModules.{0} (holomorphicStructureSheaf E X) where
  obj B := moduleTensor A B
  map f := moduleTensorMap (𝟙 A) f
  map_id B := moduleTensorMap_id A B
  map_comp f g := by rw [← moduleTensorMap_comp,Category.comp_id]

/-- The tensor functor of ringed spaces acts on the first factor. -/
private theorem tensor_map_eq {B B' : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (f : B ⟶ B') : (Modules.tensor (X := holomorphicRingedSpace E X) A).map f =
      moduleTensorMap f (𝟙 A) :=
  moduleTensor_hom_ext (A := B) (B := A) fun _ b a ↦
    (RankDescent.pureTensor_first (X := holomorphicRingedSpace E X) f b a).trans
      (moduleTensorMap_sectionTensor f (𝟙 A) b a).symm

/-- Exchange of the factors, as a comparison with the tensor functor of ringed spaces. -/
private def moduleTensorLeftIso :
    Modules.tensor (X := holomorphicRingedSpace E X) A ≅ moduleTensorLeft A :=
  NatIso.ofComponents (fun B ↦ moduleTensorComm B A) fun {_ B'} f ↦
    (congrArg (fun k ↦ k ≫ (moduleTensorComm B' A).hom) (tensor_map_eq A f)).trans
      (moduleTensorComm_natural f (𝟙 A))

instance additive_moduleTensorLeft : (moduleTensorLeft A).Additive where
  map_add {B B' f g} := moduleTensor_hom_ext fun U a b ↦ by
    refine (moduleTensorMap_sectionTensor (𝟙 A) (f + g) a b).trans ?_
    refine ((sectionTensorLinear A B' U a).map_add (f.val.app (op U) b) (g.val.app (op U) b)).trans ?_
    exact (congrArg₂ (· + ·) (moduleTensorMap_sectionTensor (𝟙 A) f a b)
      (moduleTensorMap_sectionTensor (𝟙 A) g a b)).symm

variable {A}

/-- Local frames give the local coordinates used in the vendored library. -/
theorem HolomorphicModule.HasLocalFrames.isFramed (hf : HasLocalFrames A r) :
    InternalHom.IsFramed (X := holomorphicRingedSpace E X) A := fun x ↦
  let ⟨U,hx,_,hs⟩ := hf x
  ⟨U,hx,Fin r,inferInstance,⟨{ coord := fun h ↦ IsFreeTuple.coeff hs h
                               res := fun h k t i ↦ IsFreeTuple.coeff_restrict hs h k t i }⟩⟩

/-- The tensor product with a module with local frames is left exact. -/
theorem HolomorphicModule.HasLocalFrames.preservesFiniteLimits_moduleTensorLeft
    (hf : HasLocalFrames A r) : PreservesFiniteLimits (moduleTensorLeft A) :=
  have := (InternalHom.flat hf.isFramed).1
  preservesFiniteLimits_of_natIso (moduleTensorLeftIso A)

/-- The tensor product with a module with local frames is right exact. Right
exactness holds for every module, by `TensorStalk.right_exact`. Only the case
needed here is stated. -/
theorem HolomorphicModule.HasLocalFrames.preservesFiniteColimits_moduleTensorLeft
    (hf : HasLocalFrames A r) : PreservesFiniteColimits (moduleTensorLeft A) :=
  have := (InternalHom.flat hf.isFramed).2
  preservesFiniteColimits_of_natIso (moduleTensorLeftIso A)

variable (A) in
/-- The tensor product with `A` is exact. -/
class IsTensorExact : Prop where
  finiteLimits : PreservesFiniteLimits (moduleTensorLeft A)
  finiteColimits : PreservesFiniteColimits (moduleTensorLeft A)

attribute [instance] IsTensorExact.finiteLimits IsTensorExact.finiteColimits

theorem HolomorphicModule.HasLocalFrames.isTensorExact {r : ℕ} (hf : HasLocalFrames A r) :
    IsTensorExact A :=
  ⟨hf.preservesFiniteLimits_moduleTensorLeft,hf.preservesFiniteColimits_moduleTensorLeft⟩

/-- A map of the first factors, as a natural transformation. -/
def moduleTensorLeftMap {A A' : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (f : A ⟶ A') :
    moduleTensorLeft A ⟶ moduleTensorLeft A' where
  app B := show moduleTensor A B ⟶ moduleTensor A' B from moduleTensorMap f (𝟙 B)
  naturality _ _ g := moduleTensorMap_exchange f g

/-- The tensor product with the structure sheaf is the identity functor. -/
def moduleTensorLeftUnit : moduleTensorLeft (unitModule E X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun B ↦ unitModuleTensor B) fun g ↦ unitModuleTensor_natural g

instance isTensorExact_unit : IsTensorExact (unitModule E X) :=
  ⟨preservesFiniteLimits_of_natIso moduleTensorLeftUnit.symm,
    preservesFiniteColimits_of_natIso moduleTensorLeftUnit.symm⟩

variable {B : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

variable (B) in
/-- The tensor product with `B` on the right. -/
def moduleTensorRight : SheafOfModules.{0} (holomorphicStructureSheaf E X) ⥤
    SheafOfModules.{0} (holomorphicStructureSheaf E X) where
  obj A := moduleTensor A B
  map f := moduleTensorMap f (𝟙 B)
  map_id A := moduleTensorMap_id A B
  map_comp f g := by rw [← moduleTensorMap_comp,Category.comp_id]

instance additive_moduleTensorRight : (moduleTensorRight B).Additive where
  map_add {A A' f g} := moduleTensor_hom_ext fun U a b ↦ by
    refine (moduleTensorMap_sectionTensor (f + g) (𝟙 B) a b).trans ?_
    refine (LinearMap.congr_fun ((sectionTensorLinear A' B U).map_add
      (f.val.app (op U) a) (g.val.app (op U) a)) b).trans ?_
    exact (congrArg₂ (· + ·) (moduleTensorMap_sectionTensor f (𝟙 B) a b)
      (moduleTensorMap_sectionTensor g (𝟙 B) a b)).symm

/-- The tensor functor of ringed spaces is the tensor product on the right. -/
private def moduleTensorRightIso :
    Modules.tensor (X := holomorphicRingedSpace E X) B ≅ moduleTensorRight B :=
  NatIso.ofComponents (fun A ↦ Iso.refl (moduleTensor A B)) fun f ↦
    (Category.comp_id _).trans ((tensor_map_eq B f).trans (Category.id_comp _).symm)

/-- The hypothesis in the terms of the vendored library. -/
theorem IsTensorExact.flat [IsTensorExact A] :
    Modules.Flat (X := holomorphicRingedSpace E X) A := by
  have h₁ : PreservesFiniteLimits (moduleTensorLeft A) := IsTensorExact.finiteLimits
  have h₂ : PreservesFiniteColimits (moduleTensorLeft A) := IsTensorExact.finiteColimits
  exact ⟨@preservesFiniteLimits_of_natIso _ _ _ _ _ _ (moduleTensorLeftIso A).symm h₁,
    @preservesFiniteColimits_of_natIso _ _ _ _ _ _ (moduleTensorLeftIso A).symm h₂⟩

/-- A short exact sequence whose last term has an exact tensor product stays exact
after the tensor product with any module. -/
theorem shortExact_moduleTensorRight
    {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))} [IsTensorExact S.X₃]
    (hS : S.ShortExact) (B : SheafOfModules.{0} (holomorphicStructureSheaf E X)) :
    (S.map (moduleTensorRight B)).ShortExact := by
  let Y := holomorphicRingedSpace E X
  let F := Modules.tensor (X := Y) B
  have hr : PreservesFiniteColimits F := TensorStalk.right_exact (X := Y) B
  have : F.Additive := @ANNS.ChapterII.remark_3_39_right _ _ _ _ _ _ F hr
  have hF : (S.map F).ShortExact := by
    have := hS.epi_g
    have hs := (TensorStalk.shortExact_iff (X := Y) S).mp hS
    have hm : Mono (F.map S.f) := (TensorStalk.tensor_mono_iff (X := Y) B S.f).mpr fun x ↦ by
      have := TensorStalk.flat_stalk (X := Y) S.X₃ IsTensorExact.flat x
      rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
      exact LinearMap.lTensor_injective_of_exact_of_flat _ (hs x).2.2 _ (hs x).1 (hs x).2.1 _
    exact ShortComplex.ShortExact.mk'
      ((TensorStalk.tensor_exact_iff (X := Y) B S).mpr fun x ↦ rTensor_exact _ (hs x).2.1 (hs x).2.2)
      hm (Descent.Twist.tensor_epi (X := Y) B S.g)
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (moduleTensorRightIso (B := B))) hF

end ComplexGeometry
