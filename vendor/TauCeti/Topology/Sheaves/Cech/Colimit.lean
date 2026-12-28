/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Cech/Colimit.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Sites.GlobalSections

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit
public import TauCeti.Topology.Sheaves.Cech.Basic
public import TauCeti.Topology.Sheaves.CoverSystems

/-!
# Čech cohomology of presheaves on a topological space

The Čech cohomology of a presheaf `P` on an arbitrary topological space `X` is the colimit, over
open covers ordered by refinement, of the cohomology of the Čech complexes `Č(U, P)`. The open
covers of `X` do not form a small system, but the point-neighborhood covers do
(`TauCeti.Topology.PointOpenCover`): they are indexed by `X` itself, every small open cover is
refined by one of them, and any two of them have a common refinement. So the Čech cohomology is
defined here as the colimit over point-neighborhood covers, using the colimit of
`TauCeti.CategoryTheory.cechCohomology`. Its transition maps are induced by refinement maps and do
not depend on their choice.

No hypothesis is made on `X`. On the empty space the only point-neighborhood cover is the empty
family, whose Čech complex vanishes, so the Čech cohomology of every presheaf vanishes, even when
`P(∅)` does not. For a sheaf `F`, the augmentations identify the degree `0` Čech cohomology with the
global sections `F(X)`.

## Main definitions

* `TauCeti.Topology.cechCohomology X A n`: the degree `n` Čech cohomology of presheaves on `X`
  with values in `A`, as a functor of the presheaf.
* `TauCeti.Topology.cechCohomologyZeroIso F`: for a sheaf `F`, the identification of its degree
  `0` Čech cohomology with `F(X)`.

## Main results

* `TauCeti.Topology.isZero_cechCohomology_obj_of_isEmpty`: on the empty space, the Čech cohomology
  of every presheaf vanishes in every degree.
* `TauCeti.Topology.isZero_cechCohomology_obj_of_isZero`: the Čech cohomology of a presheaf whose
  values are all zero vanishes in every degree.
* `TauCeti.Topology.cechCohomologyZeroIso_hom`: the identification in degree `0` is the
  augmentation of the Čech complex of any point-neighborhood cover, followed by its structure map.
* `TauCeti.Topology.cechCohomologyZeroIso_hom_naturality`: the identification in degree `0` is
  natural in the sheaf.

## References

* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY), and Lemma 20.9.2 (tag 01EG) for
  degree `0`.
* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, arXiv:1309.2370v6, Appendix A, Remark A.4.2 and Definition A.4.3.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe v' u u'

namespace TauCeti.Topology

variable (X : TopCat.{u}) (A : Type u') [Category.{v'} A] [Preadditive A] [HasProducts.{u} A]
  [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A] (n : ℕ)

/-- The degree `n` Čech cohomology of presheaves on `X` with values in `A`: the colimit over the
point-neighborhood covers `U`, ordered by refinement, of the degree `n` cohomology of the Čech
complexes `Č(U, P)`. The transition maps are induced by refinement maps
(`TauCeti.CategoryTheory.cechCohomologyDiagram_map`). -/
abbrev cechCohomology : ((Opens X)ᵒᵖ ⥤ A) ⥤ A :=
  TauCeti.CategoryTheory.cechCohomology A PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n

variable {X A} [HasZeroObject A] (F : Sheaf (Opens.grothendieckTopology X) A)

/-- The degree `0` Čech cohomology of a sheaf `F` on `X` is its object of global sections `F(X)`.
-/
def cechCohomologyZeroIso : F.obj.obj (op ⊤) ≅ (cechCohomology X A 0).obj F.obj :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso _ _ isTerminalTop F.obj fun U ↦
    quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top U.opens U.isOpenCover F

/-- The identification of the degree `0` Čech cohomology of a sheaf with its global sections is
natural in the sheaf. -/
@[reassoc]
theorem cechCohomologyZeroIso_hom_naturality {G : Sheaf (Opens.grothendieckTopology X) A}
    (f : F ⟶ G) :
    f.hom.app (op ⊤) ≫ (cechCohomologyZeroIso G).hom =
      (cechCohomologyZeroIso F).hom ≫ (cechCohomology X A 0).map f.hom :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso_hom_naturality _ _ isTerminalTop F.obj f.hom _ _

section GlobalSections

variable [HasWeakSheafify (Opens.grothendieckTopology X) A]

/-- Global sections are degree-zero native Čech cohomology, in the original coefficient
category and without a relation between the base and coefficient universes. -/
def sectionsIsoCechZero :
    (Sheaf.Γ (Opens.grothendieckTopology X) A).obj F ≅
      (cechCohomology X A 0).obj F.obj :=
  (Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).app F ≪≫ cechCohomologyZeroIso F

/-- The global-section comparison is the native section evaluation followed by the Čech
augmentation isomorphism. -/
@[reassoc]
lemma sectionsIsoCechZero_hom :
    (sectionsIsoCechZero F).hom =
      (Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).hom.app F ≫
        (cechCohomologyZeroIso F).hom := by
  rw [sectionsIsoCechZero, Iso.trans_hom, Iso.app_hom]

variable {F} in
/-- The native degree-zero identification is natural in the sheaf. -/
@[reassoc]
lemma sectionsIsoCechZero_hom_naturality {G : Sheaf (Opens.grothendieckTopology X) A}
    (f : F ⟶ G) :
    (Sheaf.Γ (Opens.grothendieckTopology X) A).map f ≫ (sectionsIsoCechZero G).hom =
      (sectionsIsoCechZero F).hom ≫ (cechCohomology X A 0).map f.hom := by
  simp only [sectionsIsoCechZero_hom, Category.assoc,
    ← cechCohomologyZeroIso_hom_naturality F f]
  exact (Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop).hom.naturality_assoc f _

end GlobalSections

end TauCeti.Topology

namespace TauCeti.Topology.PointOpenCover

universe u₁ a₁ b₁

open CategoryTheory Limits TopologicalSpace Opposite TauCeti.CategoryTheory

variable {X : TopCat.{u₁}} {A : Type a₁} [Category.{b₁} A] [Preadditive A]
  [HasProducts.{u₁} A] [CategoryWithHomology A]
  [HasColimitsOfShape (PointOpenCover X) A]

end TauCeti.Topology.PointOpenCover
