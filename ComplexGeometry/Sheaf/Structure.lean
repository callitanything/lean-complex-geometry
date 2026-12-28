module

public import ComplexGeometry.Manifold.HolomorphicFunction
public import Mathlib.Geometry.Manifold.Sheaf.LocallyRingedSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

/-!
# Structure sheaf and direct image on complex manifolds

The structure sheaf and the pullback of scalars come from Mathlib's locally
ringed space. Their direct image in modules uses restriction of scalars.
In this categorical comparison the manifold carriers live in the same
universe as the field of complex numbers.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

/-- Push a sheaf of modules along a continuous map with a map of ring sheaves. -/
abbrev modulesPushforward {X Y : TopCat.{0}} (π : X ⟶ Y)
    {R : TopCat.Sheaf RingCat.{0} X} {S : TopCat.Sheaf RingCat.{0} Y}
    (φ : S ⟶ (TopCat.Sheaf.pushforward RingCat π).obj R) :
    SheafOfModules.{0} R ⥤ SheafOfModules.{0} S :=
  SheafOfModules.pushforward (F := Opens.map π) φ

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M]

/-- The holomorphic structure sheaf in the category of rings. -/
abbrev holomorphicStructureSheaf : TopCat.Sheaf RingCat.{0} (TopCat.of M) :=
  smoothSheafRing 𝓘(ℂ, E) 𝓘(ℂ) M ℂ

theorem holomorphicStructureSheaf_eq :
    holomorphicStructureSheaf E M =
      (sheafCompose _ (forget₂ CommRingCat RingCat)).obj
        (ChartedSpace.locallyRingedSpace 𝓘(ℂ, E) M).toSheafedSpace.sheaf := by
  rfl

variable {E M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type} [TopologicalSpace N] [ChartedSpace F N] {f : M → N}
  (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f)

/-- The morphism of ring sheaves induced by a holomorphic map. -/
def holomorphicStructureMap :
    holomorphicStructureSheaf F N ⟶
      (TopCat.Sheaf.pushforward RingCat (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (holomorphicStructureSheaf E M) :=
  (sheafCompose _ (forget₂ CommRingCat RingCat)).map
    (hf.smoothSheafCommRingHom (I := 𝓘(ℂ)) (R := ℂ) _ _ f)

/-- The pushforward on modules over the holomorphic structure sheaf. -/
abbrev holomorphicPushforward :
    SheafOfModules.{0} (holomorphicStructureSheaf E M) ⥤
      SheafOfModules.{0} (holomorphicStructureSheaf F N) :=
  modulesPushforward (TopCat.ofHom ⟨f, hf.continuous⟩)
    (holomorphicStructureMap hf)

/-- Direct image of the structure sheaf as a module on the target. -/
abbrev holomorphicDirectImage : SheafOfModules.{0} (holomorphicStructureSheaf F N) :=
  (holomorphicPushforward hf).obj (.unit _)

theorem holomorphicStructureMap_app (U : Opens N) (g : HolomorphicFunction F U)
    (x : Opens.comap ⟨f, hf.continuous⟩ U) :
    (show HolomorphicFunction E (Opens.comap ⟨f, hf.continuous⟩ U) from
      (holomorphicStructureMap hf).hom.app (op U) g) x = g ⟨f x, x.2⟩ := by
  rfl

theorem holomorphicDirectImage_smul_apply (U : Opens N)
    (g : (holomorphicStructureSheaf F N).obj.obj (op U))
    (s : (holomorphicDirectImage hf).val.obj (op U))
    (x : Opens.comap ⟨f, hf.continuous⟩ U) :
    (show HolomorphicFunction E (Opens.comap ⟨f, hf.continuous⟩ U) from g • s) x =
      (show HolomorphicFunction F U from g) ⟨f x, x.2⟩ *
        (show HolomorphicFunction E (Opens.comap ⟨f, hf.continuous⟩ U) from s) x := by
  rfl

end ComplexGeometry
