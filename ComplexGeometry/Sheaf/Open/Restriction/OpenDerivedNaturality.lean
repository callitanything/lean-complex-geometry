module

import ComplexGeometry.Sheaf.Open.Restriction.RestrictedResolution
public import Oka.OpenResolution

/-!
# Naturality for a commuting square with open restrictions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace OpenImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
  {L M N : SheafOfModules.{0} A}

open HomologicalComplex

variable (D : Opens X) (U : Opens Y)
  (T : SheafOfModules.{0} A ⥤ SheafOfModules.{0} R) [T.Additive]
  (W : SheafOfModules.{0} (ring D A) ⥤ SheafOfModules.{0} (ring U R)) [W.Additive]
  (e : T ⋙ resF U R ≅ resF D A ⋙ W)

theorem homology_restrict {I J : CochainComplex (SheafOfModules.{0} R) ℕ} (φ : I ⟶ J)
    (q : ℕ) [CategoryTheory.Functor.PreservesHomology (resF U R)] :
    (resF U R).map (homologyMap φ q) ≫ ((J.sc q).mapHomologyIso (resF U R)).inv =
      ((I.sc q).mapHomologyIso (resF U R)).inv ≫
        homologyMap (((resF U R).mapHomologicalComplex _).map φ) q :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ q).map φ) _

theorem derived_naturality (f : L ⟶ M) (q : ℕ) :
    (resF U R).map ((T.rightDerived q).map f) ≫ (derived D U T W e M q).hom =
      (derived D U T W e L q).hom ≫ (W.rightDerived q).map ((resF D A).map f) := by
  let I := injectiveResolution L
  let J := injectiveResolution M
  let φ := InjectiveResolution.desc f J I
  have h := InjectiveResolution.desc_commutes_zero f J I
  let c := ComplexShape.up ℕ
  let t := Functor.mapHomologicalComplexCompIso e c ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (resF D A ⋙ W)) c).symm
  have ha := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ h T q
  have hb := InjectiveResolution.isoRightDerivedObj_inv_naturality ((resF D A).map f)
    (resolution D I) (resolution D J) (((resF D A).mapHomologicalComplex c).map φ)
    (resolution_comm D f I J φ h) W q
  have h₁ := (resF U R).map_commSq (CommSq.mk ha)
  have := preserves U R
  have h₂ := CommSq.mk (homology_restrict U ((T.mapHomologicalComplex c).map φ) q)
  have h₃ := (homologyFunctor _ c q).map_commSq (CommSq.mk (t.hom.naturality φ))
  have h₄ := CommSq.mk hb
  exact (h₁.vert_comp (h₂.vert_comp (h₃.vert_comp h₄.flip))).w

end OpenImage

end ComplexGeometry
