module

import ComplexGeometry.LineBundle.Morphism.HomOnOfFrame
import ComplexGeometry.LineBundle.Sheaf.RecoverFrame
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalComparison
public import ComplexGeometry.Sheaf.Module.Hom.Basic
public import ComplexGeometry.LineBundle.Morphism.Basic
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# Homomorphisms of line bundles and of their modules

A section of the line `Hom(L,K)` acts on sections of `L` by multiplication
in the preferred frames. This identifies its module with the module of
homomorphisms.
-/

@[expose] public noncomputable section

open Function TopologicalSpace IsManifold CategoryTheory Opposite
open scoped ContDiff Manifold

namespace ComplexGeometry.LineCocycle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open HolomorphicModule

variable {E ι κ : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (L : LineCocycle E X ι) (K : LineCocycle E X κ)
  {U V : Opens X}

/-- Multiplication of sections of `L` by a section of `Hom(L,K)`. -/
def multiplyOn (a : (L.homLine K).sectionsOn U) (h : V ≤ U) :
    L.sectionsOn V →ₗ[HolomorphicFunction E V] K.sectionsOn V where
  toFun s := ⟨_,(L.restrict V).hom_mul_mem (K.restrict V)
    ((L.homLine K).restrictSections h a).property s.property⟩
  map_add' s t := Subtype.ext (funext fun z ↦
    mul_add (a.val (Opens.inclusion h z)) (s.val z) (t.val z))
  map_smul' r s := Subtype.ext (funext fun z ↦
    mul_left_comm (a.val (Opens.inclusion h z)) (r z) (s.val z))

theorem multiplyOn_apply (a : (L.homLine K).sectionsOn U) (h : V ≤ U) (s : L.sectionsOn V) (z : V) :
    (L.multiplyOn K a h s).val z = a.val (Opens.inclusion h z) * s.val z := rfl

variable (U) in
/-- Sections of `Hom(L,K)` as homomorphisms of modules. -/
def homLineToModuleHom : (L.homLine K).sectionsOn U →ₗ[HolomorphicFunction E U]
    onOpen (moduleHom L.moduleSheaf K.moduleSheaf) U where
  toFun a := homSection (N := L.moduleSheaf) (P := K.moduleSheaf)
    (fun _ h ↦ L.multiplyOn K a h) (fun _ _ _ ↦ rfl)
  map_add' a b := hom_section_ext fun _ h s ↦ Subtype.ext (funext fun z ↦
    add_mul (a.val (Opens.inclusion h z)) (b.val (Opens.inclusion h z)) ((show L.sectionsOn _ from s).val z))
  map_smul' r a := hom_section_ext fun _ h s ↦ Subtype.ext (funext fun z ↦
    mul_assoc (r (Opens.inclusion h z)) (a.val (Opens.inclusion h z))
      ((show L.sectionsOn _ from s).val z))

theorem homAt_homLineToModuleHom (a : (L.homLine K).sectionsOn U) (h : V ≤ U) (s : L.sectionsOn V) :
    (show K.sectionsOn V from homAt (N := L.moduleSheaf) (P := K.moduleSheaf)
      (L.homLineToModuleHom K U a) h s) = L.multiplyOn K a h s := rfl

theorem bijective_homLineToModuleHom {i : ι} (h : U ≤ L.domain i) :
    Bijective (L.homLineToModuleHom K U) := by
  let s : L.sectionsOn U := L.localFrame h
  have hs (x : U) : s.val x ≠ 0 := L.localFrame_ne_zero h x
  constructor
  · intro a b hab
    apply Subtype.ext
    funext x
    have hx := congrArg (fun u : onOpen (moduleHom L.moduleSheaf K.moduleSheaf) U ↦
      (show K.sectionsOn U from homAt (N := L.moduleSheaf) (P := K.moduleSheaf) u le_rfl s).val x) hab
    exact mul_right_cancel₀ (hs x) hx
  · intro u
    let v : K.sectionsOn U := homAt (N := L.moduleSheaf) (P := K.moduleSheaf) u le_rfl s
    refine ⟨homOnOfFrame hs le_rfl v,hom_section_ext fun V k t ↦ ?_⟩
    obtain ⟨g,hg⟩ := (L.isFrame_of_ne_zero hs k).surjective t
    have hf : homAt (N := L.moduleSheaf) (P := K.moduleSheaf)
        (L.homLineToModuleHom K U (homOnOfFrame hs le_rfl v)) k (HolomorphicModule.restrict L.moduleSheaf k s) =
          homAt u k (HolomorphicModule.restrict L.moduleSheaf k s) := by
      refine Eq.trans ?_ (restrict_homAt u le_rfl k s)
      apply Subtype.ext
      funext z
      exact homOnOfFrame_mul hs le_rfl v (Opens.inclusion k z)
    rw [← hg]
    change homAt _ k (g • HolomorphicModule.restrict L.moduleSheaf k s) = homAt u k (g • HolomorphicModule.restrict L.moduleSheaf k s)
    rw [map_smul,map_smul,hf]

/-- The module of `Hom(L,K)` is the module of homomorphisms. -/
def homModuleIso : (L.homLine K).moduleSheaf ≅ moduleHom L.moduleSheaf K.moduleSheaf :=
  isoOfBasis (fun U ↦ L.homLineToModuleHom K U)
    (fun _ _ _ _ ↦ hom_section_ext fun _ _ _ ↦ rfl)
    (fun U x hx ↦ ⟨U ⊓ L.domain (L.indexAt x),⟨hx,L.mem_domain x⟩,inf_le_left,
      L.bijective_homLineToModuleHom K inf_le_right⟩)

theorem homModuleIso_hom_app (a : (L.homLine K).sectionsOn U) :
    (show onOpen (moduleHom L.moduleSheaf K.moduleSheaf) U from
      (L.homModuleIso K).hom.val.app (op U) a) = L.homLineToModuleHom K U a :=
  isoOfBasis_hom_apply _ _ _ U _

end ComplexGeometry.LineCocycle
