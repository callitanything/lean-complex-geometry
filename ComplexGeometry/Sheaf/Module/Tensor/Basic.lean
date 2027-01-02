module

public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
public import ComplexGeometry.Sheaf.Module.Tensor.Ringed

/-!
# The tensor product of modules over holomorphic functions

The product is the sheafification of the tensor product of sections. The
pinned version of Mathlib has this only for presheaves, so the imported
construction on ringed spaces is used.

This file is the interface to that construction. It gives the map from
tensors of sections, its local injectivity and surjectivity, and maps out of
the product from bilinear maps, which are determined by products of sections.
The other files on the product use only
these properties, so the definition can be replaced here. The comparison with
the imported tensor product is in `Sheaf/Comparison/ANNS`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite AlgebraicGeometry MonoidalCategory
open scoped Manifold ContDiff TensorProduct
open ANNS.ChapterII.Ringed

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

variable (E X) in
/-- The space with its holomorphic functions, as a ringed space. It only
serves the constructions of `moduleTensor` and `moduleHom`. -/
def holomorphicRingedSpace : RingedSpace.{0} where
  carrier := TopCat.of X
  presheaf := (smoothSheafCommRing 𝓘(ℂ,E) 𝓘(ℂ) X ℂ).obj
  IsSheaf := (smoothSheafCommRing 𝓘(ℂ,E) 𝓘(ℂ) X ℂ).property

variable (A B : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {C : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V : Opens X}

/-- The tensor product of two modules over holomorphic functions. -/
def moduleTensor : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  (Modules.tensor (X := holomorphicRingedSpace E X) B).obj A

namespace HolomorphicModule

variable (U) in
/-- From tensors of sections to sections of the product. -/
def toModuleTensor : onOpen A U ⊗[HolomorphicFunction E U] onOpen B U
    →ₗ[HolomorphicFunction E U] onOpen (moduleTensor A B) U :=
  RankDescent.toTensor (X := holomorphicRingedSpace E X) A B U

/-- Restriction of tensors, on both factors. -/
def restrictTensor (h : V ≤ U) : onOpen A U ⊗[HolomorphicFunction E U] onOpen B U
    →ₛₗ[holomorphicRestrict (E := E) h] onOpen A V ⊗[HolomorphicFunction E V] onOpen B V :=
  TensorProduct.map (restrict A h) (restrict B h)

variable {A B}

private theorem restrictTensor_eq (h : V ≤ U) (z : onOpen A U ⊗[HolomorphicFunction E U] onOpen B U) :
    ((Modules.underlying (holomorphicRingedSpace E X)).obj A ⊗
      (Modules.underlying (holomorphicRingedSpace E X)).obj B).map (homOfLE h).op z =
        restrictTensor A B h z := by
  let f := ((Modules.underlying (holomorphicRingedSpace E X)).obj A ⊗
    (Modules.underlying (holomorphicRingedSpace E X)).obj B).map (homOfLE h).op
  induction z using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add y z hy hz =>
    exact (map_add f.hom y z).trans ((congrArg₂ (· + ·) hy hz).trans (map_add _ y z).symm)

theorem restrict_toModuleTensor (h : V ≤ U)
    (z : onOpen A U ⊗[HolomorphicFunction E U] onOpen B U) :
    restrict (moduleTensor A B) h (toModuleTensor A B U z) =
      toModuleTensor A B V (restrictTensor A B h z) := by
  rw [← restrictTensor_eq]
  exact (PresheafOfModules.naturality_apply ((Descent.Twist.adj (holomorphicRingedSpace E X)).unit.app
    ((Modules.underlying (holomorphicRingedSpace E X)).obj A ⊗
      (Modules.underlying (holomorphicRingedSpace E X)).obj B)) (homOfLE h).op z).symm

/-- A tensor whose section is zero vanishes near every point. -/
theorem exists_restrictTensor_eq_zero {z : onOpen A U ⊗[HolomorphicFunction E U] onOpen B U}
    (hz : toModuleTensor A B U z = 0) {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ restrictTensor A B h z = 0 := by
  let R := holomorphicRingedSpace E X
  let P := (Modules.underlying R).obj A ⊗ (Modules.underlying R).obj B
  let J := Opens.grothendieckTopology (TopCat.of X)
  have hm := Presheaf.equalizerSieve_mem J (CategoryTheory.toSheafify J P.presheaf)
    (X := op U) z 0 (hz.trans (map_zero (toModuleTensor A B U)).symm)
  obtain ⟨V,i,hV,hxV⟩ := hm x hx
  refine ⟨V,i.le,hxV,?_⟩
  exact (restrictTensor_eq i.le z).symm.trans (hV.trans (map_zero (P.map i.op).hom))

/-- Every section of the product comes locally from a tensor. -/
theorem exists_toModuleTensor (t : onOpen (moduleTensor A B) U) {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      ∃ z, toModuleTensor A B V z = restrict (moduleTensor A B) h t := by
  let R := holomorphicRingedSpace E X
  let P := (Modules.underlying R).obj A ⊗ (Modules.underlying R).obj B
  let J := Opens.grothendieckTopology (TopCat.of X)
  have hm := Presheaf.imageSieve_mem J (CategoryTheory.toSheafify J P.presheaf) (U := op U) t
  obtain ⟨V,i,⟨z,hz⟩,hxV⟩ := hm x hx
  exact ⟨V,i.le,hxV,z,hz⟩

/-- The product of two sections. -/
def sectionTensor (a : onOpen A U) (b : onOpen B U) : onOpen (moduleTensor A B) U :=
  toModuleTensor A B U (a ⊗ₜ b)

variable (A B C) in
/-- Bilinear maps on sections, compatible with restriction. -/
structure SectionBilinear where
  map (U : Opens X) : onOpen A U →ₗ[HolomorphicFunction E U]
    onOpen B U →ₗ[HolomorphicFunction E U] onOpen C U
  restrict_map {U V : Opens X} (h : V ≤ U) (a : onOpen A U) (b : onOpen B U) :
    restrict C h (map U a b) = map V (restrict A h a) (restrict B h b)

/-- The map out of the tensor product given by a bilinear map. -/
def SectionBilinear.lift (β : SectionBilinear A B C) : moduleTensor A B ⟶ C :=
  RingedTensor.Bilinear.lift (X := holomorphicRingedSpace E X) ⟨β.map,β.restrict_map⟩

/-- Maps of additive sheaves out of the product agree if they agree on
products of sections. -/
theorem moduleTensor_additive_ext {Q : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}
    {f g : (SheafOfModules.toSheaf _).obj (moduleTensor A B) ⟶ Q}
    (h : ∀ (U : Opens X) (a : onOpen A U) (b : onOpen B U),
      f.hom.app (op U) (sectionTensor a b) = g.hom.app (op U) (sectionTensor a b)) : f = g :=
  RingedTensor.additive_ext (X := holomorphicRingedSpace E X) (M := A) (N := B) h

theorem SectionBilinear.lift_sectionTensor (β : SectionBilinear A B C) (a : onOpen A U)
    (b : onOpen B U) : β.lift.val.app (op U) (sectionTensor a b) = β.map U a b :=
  RingedTensor.Bilinear.lift_pure (X := holomorphicRingedSpace E X) ⟨β.map,β.restrict_map⟩ a b

end HolomorphicModule

end ComplexGeometry
