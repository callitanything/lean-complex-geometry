/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/IntervalGenerator.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.DiskSphere

/-!
# The generator of the relative homology of the interval modulo its endpoints

The identification `TauCeti.singularHomologyCubeBoundaryPairIso R 1 : H₁(I¹, ∂I¹; R) ≅ R` is
transported from the disk pair `(D¹, S⁰)`, whose generator is sent by the connecting morphism to
the standard generator `[-e₀] - [e₀]` of reduced `H₀(S⁰)`
(`TauCeti.reducedSingularHomologyTopCatSphereIso`).
This file computes the generator explicitly: it is the **negative** of the relative class of the
standard singular simplex `t ↦ t` of the interval, that is, the class of the simplex running from
`1` to `0` (`TauCeti.singularHomologyCubeBoundaryPairIso_one_inv`).

The sign is checked through the connecting morphism, which is injective because `I¹` is
contractible. Under the homeomorphism `TauCeti.diskHomeomorphCube 1`, the point `e₀` of `S⁰` goes
to `1` and `-e₀` to `0` (the radial rescaling onto the sup-norm ball keeps the sign of the
coordinate and the affine map `x ↦ (x + 1) / 2` follows), so the generator is sent to `[0] - [1]`.
The standard simplex is sent to `[1] - [0]` (`TauCeti.cubeRelClass_singularHomologyδ`).

## Main definitions and results

* `TauCeti.cubeSimplex`, `TauCeti.cubeRelClass`: the standard `1`-simplex of `I¹` and its class in
  `H₁(I¹, ∂I¹; R)`; `TauCeti.cubeRelClass_singularHomologyMap`: its image under a map of pairs.
* `TauCeti.reducedSingularHomologyTopCatSphereIso_zero_inv_ι`: the generator of reduced `H₀(S⁰)` is
  `[-e₀] - [e₀]` (`TauCeti.sphereMinus` and `TauCeti.spherePlus`) on `TopCat.sphere 0`.
* `TauCeti.singularHomologyCubeBoundaryPairIso_one_inv`: the generator of `H₁(I¹, ∂I¹; R)` is
  `-cubeRelClass R`.
* `TauCeti.pathPairHom`: a path with endpoints in `B`, as a map of pairs `(I¹, ∂I¹) ⟶ (X, B)`;
  `TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ`: the connecting
  morphism sends the image of `cubeRelClass R` to `[γ 1] - [γ 0]`;
  `TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_of_eq`: for a loop, that image is the
  image of the absolute class of its singular simplex.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial unitInterval

universe w v u

namespace TauCeti

section Cube

/-- The point of the cube `I¹` with coordinate `t`. -/
def cubePoint (t : I) : (cubeBoundaryPair.{w} 1).fst := ULift.up fun _ ↦ t

@[simp]
lemma cubePoint_down (t : I) : (cubePoint.{w} t).down = fun _ ↦ t := by
  rw [cubePoint]

/-- An endpoint of the cube `I¹`, as a point of its boundary. -/
def cubeEnd (t : I) (ht : t = 0 ∨ t = 1) : (cubeBoundaryPair.{w} 1).snd :=
  ⟨cubePoint t, ⟨0, ht⟩⟩

/-- The endpoint `TauCeti.cubeEnd t ht` of `I¹` is the point `TauCeti.cubePoint t`. -/
lemma map_cubeEnd (t : I) (ht : t = 0 ∨ t = 1) :
    (cubeBoundaryPair.{w} 1).map (cubeEnd t ht) = cubePoint t :=
  (rfl)

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

end Cube

section Sphere

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **The standard generator of reduced `H₀(S⁰)`** is the class `[-e₀] - [e₀]`. -/
lemma reducedSingularHomologyTopCatSphereIso_zero_inv_ι :
    (reducedSingularHomologyTopCatSphereIso R 0).inv ≫
        (reducedSingularHomologyι R 0).app (TopCat.sphere.{w} 0) =
      singularHomology₀Section R sphereMinus - singularHomology₀Section R spherePlus := by
  have hid : TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.toFun ≫
      TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.invFun = 𝟙 _ := by
    ext x
    exact (diskBoundaryHomeomorph 1).symm_apply_apply x
  have hinv : (reducedSingularHomologyTopCatSphereIso R 0).inv =
      (reducedSingularHomologySphereIso R sphereZeroBasis).inv ≫
        (reducedSingularHomologyFunctor R 0).map
          (TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.invFun) := by
    apply Iso.inv_ext
    rw [reducedSingularHomologyTopCatSphereIso_hom]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
      ((Functor.map_comp _ _ _).symm.trans
        ((congrArg _ hid).trans (CategoryTheory.Functor.map_id _ _))))
  have key : (reducedSingularHomologySphereIso R sphereZeroBasis).inv ≫
      (reducedSingularHomologyFunctor R 0).map
        (TopCat.ofHom (diskBoundaryHomeomorph.{w} 1).toHomotopyEquiv.invFun) ≫
      (reducedSingularHomologyι R 0).app (TopCat.of (TopCat.diskBoundary.{w} 1)) =
        singularHomology₀Section R sphereMinus - singularHomology₀Section R spherePlus := by
    rw [(reducedSingularHomologyι R 0).naturality, ← Category.assoc,
      reducedSingularHomologySphereIso_inv_ι, Preadditive.sub_comp,
      singularHomology₀Section_naturality, singularHomology₀Section_naturality,
      sphereMinus_def, spherePlus_def]
    rfl
  rw [hinv]
  exact (Category.assoc _ _ _).trans key

lemma diskBoundaryPairToCube_snd_spherePlus :
    TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1) spherePlus = cubeEnd 1 (Or.inr rfl) := by
  refine Subtype.ext (ULift.ext
    ((diskBoundaryPairToCube_snd_apply_down (n := 1) spherePlus).trans ?_))
  rw [diskHomeomorphCube_one_of_pos _ ⟨_, rfl⟩ (by rw [spherePlus_coord]; norm_num)]
  rfl

lemma diskBoundaryPairToCube_snd_sphereMinus :
    TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1) sphereMinus = cubeEnd 0 (Or.inl rfl) := by
  refine Subtype.ext (ULift.ext
    ((diskBoundaryPairToCube_snd_apply_down (n := 1) sphereMinus).trans ?_))
  rw [diskHomeomorphCube_one_of_neg _ ⟨_, rfl⟩ (by rw [sphereMinus_coord]; norm_num)]
  rfl

end Sphere

section Generator

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The connecting morphism sends the generator of `H₁(I¹, ∂I¹; R)` to `[0] - [1]`. -/
lemma singularHomologyCubeBoundaryPairIso_one_inv_singularHomologyδ :
    (singularHomologyCubeBoundaryPairIso R 1).inv ≫
        (cubeBoundaryPair.{w} 1).singularHomologyδ R 1 0 =
      singularHomology₀Section R (cubeEnd.{w} 0 (Or.inl rfl)) -
        singularHomology₀Section R (cubeEnd.{w} 1 (Or.inr rfl)) := by
  have hm : singularHomology₀Section R sphereMinus ≫
      ((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map
        (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1)) =
      singularHomology₀Section R (cubeEnd.{w} 0 (Or.inl rfl)) :=
    (singularHomology₀Section_naturality R (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1))
      sphereMinus).trans (congrArg _ diskBoundaryPairToCube_snd_sphereMinus)
  have hp : singularHomology₀Section R spherePlus ≫
      ((AlgebraicTopology.singularHomologyFunctor C 0).obj R).map
        (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1)) =
      singularHomology₀Section R (cubeEnd.{w} 1 (Or.inr rfl)) :=
    (singularHomology₀Section_naturality R (TopPair.Hom.snd (diskBoundaryPairToCube.{w} 1))
      spherePlus).trans (congrArg _ diskBoundaryPairToCube_snd_spherePlus)
  have hδ := (singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ.{w} R 0).trans
    (reducedSingularHomologyTopCatSphereIso_zero_inv_ι R)
  have hn := TopPair.singularHomologyδ_naturality R (diskBoundaryPairToCube.{w} 1) 1 0
  rw [singularHomologyCubeBoundaryPairIso_inv, Category.assoc]
  refine (congrArg (_ ≫ ·) hn.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) hδ).trans ?_
  exact (Preadditive.sub_comp _ _ _).trans (congrArg₂ (· - ·) hm hp)

end Generator

section Path

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

end Path

end TauCeti
