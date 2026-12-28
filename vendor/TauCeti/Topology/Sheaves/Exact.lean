/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Sheaves/Exact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels

/-!
# Exactness of sheaves of abelian groups on a basis

A sequence `F₁ ⟶ F₂ ⟶ F₃` of sheaves of abelian groups on a topological space is exact as soon as
the sequences of sections `F₁(V) ⟶ F₂(V) ⟶ F₃(V)` are exact for the members `V` of a basis of the
topology (`TopCat.Sheaf.exact_of_isBasis`). Exactness of sheaves is exactness on stalks
(`TopCat.Sheaf.exact_iff_stalkFunctor_map_exact`), and every stalk is a filtered colimit of
sections over basic open neighbourhoods. The converse fails in general: exactness of sheaves only
says that a section of `F₂` killed by `F₂ ⟶ F₃` comes from `F₁` locally. It does hold when
`F₁ ⟶ F₂` is a monomorphism: then the sections of `F₁` over every open are exactly the sections of
`F₂` killed by `F₂ ⟶ F₃` (`TopCat.Sheaf.range_app_eq_ker_app`), and a map `F ⟶ F₂` is killed by
`F₂ ⟶ F₃` exactly when its sections over every open are sections of `F₁`
(`TopCat.Sheaf.comp_eq_zero_iff_range_le`).

This is how a sheaf defined as the homology of a complex of sheaves is shown to vanish, for
instance a higher direct image computed from an injective resolution: it suffices that the
complexes of sections are exact over a basis, where they compute sheaf cohomology.

In the other direction, an epimorphism of sheaves is only locally surjective on sections: a section
of the target over an open `Y` lifts near every point, on a member of any set of opens which
contains a basis of the topology of `Y` (`TopCat.Sheaf.exists_mem_lift_of_epi`). This holds for
sheaves valued in any concrete category satisfying the hypotheses of Mathlib's
`CategoryTheory.Sheaf.isLocallySurjective_iff_epi'`, such as sets, abelian groups or modules.
Conversely, a map of such sheaves which is surjective on the sections over the members of a basis
is an epimorphism (`TopCat.Sheaf.epi_of_isBasis`).

For sheaves of modules, a map `F ⟶ G` which is injective over every open, with image the kernel
of `G ⟶ H` over every open, is a kernel of `G ⟶ H` (`TopCat.Sheaf.isLimitKernelForkOfApp`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Exercise II.1.2.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u u' v' w

namespace TopCat.Sheaf

section Abelian

variable {X : TopCat.{u}}
  {S : ShortComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  {B : Set (Opens X)}

end Abelian

section ConcreteCategory

variable {X : TopCat.{u}} {B : Set (Opens X)}
  {A : Type u'} [Category.{v'} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory.{w} A FA]
  [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective A]
  [HasSheafify (Opens.grothendieckTopology X) A]
  [(Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget A)]
  [Balanced (CategoryTheory.Sheaf (Opens.grothendieckTopology X) A)]

/-- Let `B` be a set of opens containing a basis of the topology of an open `Y`. Along an
epimorphism of sheaves `π : F ⟶ G` valued in a concrete category `A` satisfying the hypotheses of
`CategoryTheory.Sheaf.isLocallySurjective_iff_epi'` (for instance sets, abelian groups or modules),
a section of `G` over `Y` lifts, near every point of `Y`, on a member of `B` contained in `Y`. -/
theorem exists_mem_lift_of_epi {Y : Opens X}
    (hbasis : ∀ V : Opens X, V ≤ Y → ∀ x ∈ V, ∃ W ∈ B, x ∈ W ∧ W ≤ V)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) A} (π : F ⟶ G) [Epi π]
    (s : ToType (G.obj.obj (op Y))) (x : X) (hx : x ∈ Y) :
    ∃ V ∈ B, x ∈ V ∧ ∃ h : V ≤ Y, ∃ t : ToType (F.obj.obj (op V)),
      π.hom.app (op V) t = G.obj.map (homOfLE h).op s := by
  have : CategoryTheory.Sheaf.IsLocallySurjective π :=
    (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ π).2 inferInstance
  obtain ⟨V, f, ⟨t, ht⟩, hxV⟩ :=
    CategoryTheory.Presheaf.imageSieve_mem (Opens.grothendieckTopology X) π.hom s x hx
  obtain ⟨W, hW, hxW, hWV⟩ := hbasis V f.le x hxV
  refine ⟨W, hW, hxW, hWV.trans f.le, F.obj.map (homOfLE hWV).op t, ?_⟩
  rw [← ConcreteCategory.comp_apply, π.hom.naturality, ConcreteCategory.comp_apply, ht,
    ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
  rfl

end ConcreteCategory

section Modules

variable {X : TopCat.{u}} {R : Type v'} [Ring R] {F G H : TopCat.Sheaf (ModuleCat.{w} R) X}

end Modules

end TopCat.Sheaf
