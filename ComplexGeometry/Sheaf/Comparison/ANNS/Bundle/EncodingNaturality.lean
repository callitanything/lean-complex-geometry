module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormDolbeault

/-!
# Dependence of the Dolbeault comparison on the coefficients

The comparison is determined by the map which sends a section of the
coefficient sheaf to its closed form of type `(p,0)`. Two presentations of
the coefficients with the same forms give the same map on classes.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry TopologicalSpace IsManifold CategoryTheory
open HolBundle.Presentation ANNS.ChapterII AnalyticGeometry.CartanSerre

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable {r s t p : ℕ} {B : HolBundle.Object (coordinateAtlas E M e) r}
variable {W : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

/-- Sections of the coefficients and closed forms of type `(p,0)`, as an
isomorphism of additive sheaves. -/
def encodedSheafMap {F : HolBundle.Object (coordinateAtlas E M e) s}
    (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf) :
    (SheafOfModules.toSheaf _).obj (changeBase E M e W) ≅
      Dolbeault.additiveSheaf B.data (pure E M e) p :=
  (SheafOfModules.toSheaf _).mapIso i ≪≫ Dolbeault.additiveIso (pure E M e) C

/-- The class in the resolution by smooth forms, before coefficients enter. -/
def resolutionClass (q : ℕ) (v : Dolbeault.Dol B.data p q) :
    (Dolbeault.additiveSheaf B.data (pure E M e) p).H q :=
  Underlying.compare (X := TopCat.of M) (Dolbeault.coeff B.data (pure E M e) p) q
    ((Dolbeault.ordinaryA B.data (pure E M e) p q).symm v)

theorem encodedEquiv_apply {F : HolBundle.Object (coordinateAtlas E M e) s}
    (C : B.data.Encoding F.data p) (i : changeBase E M e W ≅ F.sheaf) (q : ℕ)
    (v : Dolbeault.Dol B.data p q) :
    encodedEquiv E M e B W C i q v =
      Sheaf.H.map (encodedSheafMap E M e C i).inv q (resolutionClass E M e q v) := by
  let x := Sheaf.H.map (Dolbeault.additiveIso (pure E M e) C).inv q (resolutionClass E M e q v)
  have h := Underlying.compare_natural i.symm.hom q ((Underlying.compare F.sheaf q).symm x)
  rw [AddEquiv.apply_symm_apply] at h
  refine h.trans ?_
  exact (Sheaf.H.map_comp_apply _ _ _).symm

/-- The comparison is natural for isomorphisms of the coefficient modules. -/
theorem moduleCohomologyMap_encodedEquiv {W' : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
    {F : HolBundle.Object (coordinateAtlas E M e) s} (C : B.data.Encoding F.data p)
    (k : W ≅ W') (i : changeBase E M e W' ≅ F.sheaf) (q : ℕ) (v : Dolbeault.Dol B.data p q) :
    moduleCohomologyMap q k.hom (encodedEquiv E M e B W C
      ((SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso k ≪≫ i) q v) =
        encodedEquiv E M e B W' C i q v := by
  let K := (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso k
  let m := (SheafOfModules.toSheaf _).map K.hom
  have hm : (encodedSheafMap E M e C (K ≪≫ i)).inv ≫ m = (encodedSheafMap E M e C i).inv := by
    simp only [encodedSheafMap,m,Functor.mapIso_trans,Iso.trans_inv,Functor.mapIso_inv,
      Category.assoc,← Functor.map_comp,Iso.inv_hom_id,Category.comp_id]
  have h₁ := encodedEquiv_apply E M e C (K ≪≫ i) q v
  have h₂ := encodedEquiv_apply E M e C i q v
  refine (congrArg (Sheaf.H.map m q) h₁).trans (Eq.trans ?_ h₂.symm)
  exact (Sheaf.H.map_comp_apply _ _ _).symm.trans
    (congrArg (fun f ↦ Sheaf.H.map f q (resolutionClass E M e q v)) hm)

/-- Equal closed forms of sections give equal comparisons, even when the
coefficients come from different bundles. -/
theorem encodedEquiv_congr {F : HolBundle.Object (coordinateAtlas E M e) s}
    {G : HolBundle.Object (coordinateAtlas E M e) t}
    (C : B.data.Encoding F.data p) (D : B.data.Encoding G.data p)
    (i : changeBase E M e W ≅ F.sheaf) (j : changeBase E M e W ≅ G.sheaf)
    (h : (encodedSheafMap E M e C i).hom = (encodedSheafMap E M e D j).hom) (q : ℕ) :
    encodedEquiv E M e B W C i q = encodedEquiv E M e B W D j q := by
  have he : encodedSheafMap E M e C i = encodedSheafMap E M e D j := Iso.ext h
  apply LinearEquiv.ext
  intro v
  rw [encodedEquiv_apply,encodedEquiv_apply,he]

/-- Changing the coefficients after the comparison of forms gives the comparison
for the composite identification. -/
theorem throughIso_serreComparison {S : Serre.Coefficients (coordinateAtlas E M e)}
    {W : SheafOfModules.{0} (holomorphicStructureSheaf E M)} {s t p : ℕ}
    {B : HolBundle.Object (coordinateAtlas E M e) s}
    {F : HolBundle.Object (coordinateAtlas E M e) t} (C : B.data.Encoding F.data p)
    (i : S ≅ F.sheaf) (k : S ≅ changeBase E M e W) (q : ℕ) (v : Dolbeault.Dol B.data p q) :
    let _ := scalarModule S (coordinateAtlas E M e).object.scalar q
    throughIso E M e _ _ k q (Serre.comparison (pure E M e) C i q v) =
      encodedEquiv E M e B W C (k.symm ≪≫ i) q v := by
  let _ := scalarModule S (coordinateAtlas E M e).object.scalar q
  let _ := scalarModule F.sheaf (coordinateAtlas E M e).object.scalar q
  let x := Dolbeault.sheafComparison (pure E M e) C q v
  exact congrArg (SerreDuality.groupComparison E M e W q)
    (ConcreteCategory.congr_hom
      ((Underlying.D (coordinateAtlas E M e).scalarSheaf q).map_comp i.inv k.hom) x).symm

end ComplexGeometry.ANNSComparison
