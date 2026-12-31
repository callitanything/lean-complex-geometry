module

public import ComplexGeometry.Sheaf.Module.Tensor.Maps
public import ANNS.ChapterII.InternalHomSheaf

/-!
# The sheaf of homomorphisms between modules

A section over an open set is a family of linear maps on all smaller open
sets, compatible with restriction. The imported construction on ringed
spaces is used.

This file is the interface to that construction. It gives evaluation,
restriction, extensionality and the section of a compatible family. Outside
the comparison with the imported construction, the files on homomorphisms do
not name it, but some proofs use that evaluation, restriction and the module
operations compute.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace IsManifold Opposite
open scoped Manifold ContDiff
open ANNS.ChapterII.Ringed

namespace ComplexGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable (N P : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {U V W : Opens X}

/-- Homomorphisms from `N` to `P` as a module over holomorphic functions. -/
def moduleHom : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  InternalHom.homSheaf (X := holomorphicRingedSpace E X) N P

/-- The dual module. -/
def moduleDual : SheafOfModules.{0} (holomorphicStructureSheaf E X) :=
  moduleHom N (unitModule E X)

namespace HolomorphicModule

variable {N P}

/-- The value of a section of homomorphisms on a smaller open set. -/
def homAt (f : onOpen (moduleHom N P) U) (h : V ≤ U) :
    onOpen N V →ₗ[HolomorphicFunction E V] onOpen P V :=
  InternalHom.atOpen (X := holomorphicRingedSpace E X) (M := N) (N := P) (U := U) f h

theorem restrict_homAt (f : onOpen (moduleHom N P) U) (h : V ≤ U) (k : W ≤ V) (a : onOpen N V) :
    restrict P k (homAt f h a) = homAt f (k.trans h) (restrict N k a) :=
  InternalHom.natural (X := holomorphicRingedSpace E X) (M := N) (N := P) (U := U) f h k a

theorem hom_section_ext {f g : onOpen (moduleHom N P) U}
    (h : ∀ (V : Opens X) (i : V ≤ U) (a : onOpen N V), homAt f i a = homAt g i a) : f = g :=
  InternalHom.ext (X := holomorphicRingedSpace E X) (M := N) (N := P) (U := U)
    (fun {V} i a ↦ h V i a)

/-- A compatible family of linear maps as a section. -/
def homSection (f : ∀ V : Opens X, V ≤ U → onOpen N V →ₗ[HolomorphicFunction E V] onOpen P V)
    (hf : ∀ {V W : Opens X} (h : V ≤ U) (k : W ≤ V) (a : onOpen N V),
      restrict P k (f V h a) = f W (k.trans h) (restrict N k a)) : onOpen (moduleHom N P) U :=
  (⟨fun i ↦ f i.val i.property,fun i j a ↦ hf i j a⟩ :
    InternalHom.sections (X := holomorphicRingedSpace E X) N P U)

theorem homAt_homSection
    (f : ∀ V : Opens X, V ≤ U → onOpen N V →ₗ[HolomorphicFunction E V] onOpen P V)
    (hf : ∀ {V W : Opens X} (h : V ≤ U) (k : W ≤ V) (a : onOpen N V),
      restrict P k (f V h a) = f W (k.trans h) (restrict N k a)) (h : V ≤ U) (a : onOpen N V) :
    homAt (homSection f hf) h a = f V h a := rfl

theorem homAt_restrict (f : onOpen (moduleHom N P) U) (h : V ≤ U) (k : W ≤ V) (a : onOpen N W) :
    homAt (restrict (moduleHom N P) h f) k a = homAt f (k.trans h) a := rfl

theorem homAt_add (f g : onOpen (moduleHom N P) U) (h : V ≤ U) (a : onOpen N V) :
    homAt (f + g) h a = homAt f h a + homAt g h a := rfl

theorem homAt_smul (r : HolomorphicFunction E U) (f : onOpen (moduleHom N P) U) (h : V ≤ U)
    (a : onOpen N V) : homAt (r • f) h a = holomorphicRestrict (E := E) h r • homAt f h a := rfl

/-- The value of a linear form on a smaller open set, as a function. -/
def dualAt (f : onOpen (moduleDual N) U) (h : V ≤ U) :
    onOpen N V →ₗ[HolomorphicFunction E V] HolomorphicFunction E V :=
  homAt (N := N) (P := unitModule E X) f h

theorem dual_section_ext {f g : onOpen (moduleDual N) U}
    (h : ∀ (V : Opens X) (i : V ≤ U) (a : onOpen N V), dualAt f i a = dualAt g i a) : f = g :=
  hom_section_ext (N := N) (P := unitModule E X) h

theorem dualAt_restrict (f : onOpen (moduleDual N) U) (h : V ≤ U) (k : W ≤ V) (a : onOpen N W) :
    dualAt (restrict (moduleDual N) h f) k a = dualAt f (k.trans h) a := rfl

theorem restrict_dualAt (f : onOpen (moduleDual N) U) (h : V ≤ U) (k : W ≤ V) (a : onOpen N V) :
    holomorphicRestrict (E := E) k (dualAt f h a) = dualAt f (k.trans h) (restrict N k a) :=
  restrict_homAt (N := N) (P := unitModule E X) f h k a

end HolomorphicModule

end ComplexGeometry
