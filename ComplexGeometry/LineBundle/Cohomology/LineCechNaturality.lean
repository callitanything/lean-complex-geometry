module

public import ComplexGeometry.LineBundle.Cohomology.LineCech
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf

/-!
# Naturality of Čech comparison for line bundles

The same map of lines acts on its vector sheaf and on its module
over the structure sheaf. These maps agree in cohomology under the
comparison with the additive sheaf.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open CategoryTheory TopologicalSpace Opposite TauCeti.Topology

variable {E ι κ : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}

def Hom.vectorSheafMap (a : L.Hom K) : L.sheaf ⟶ K.sheaf := by
  refine ⟨{ app := fun U ↦ ModuleCat.ofHom ((a.mapOn (unop U)).restrictScalars ℂ)
            naturality := ?_ }⟩
  intro U V i
  ext s
  exact (a.restrict_mapOn i.unop.le s).symm

theorem Hom.vectorSheafMap_apply (a : L.Hom K) (U : Opens M) (s : L.sectionsOn U) :
    a.vectorSheafMap.hom.app (op U) s = a.mapOn U s := by
  rfl

theorem Hom.forget_vectorSheafMap (a : L.Hom K) :
    (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map a.vectorSheafMap =
      additiveSheafMap a.moduleMap := by
  ext U s
  rfl

theorem derivedVectorSectionsEquiv_naturality (a : L.Hom K) (n : ℕ)
    (x : L.derivedVectorSections n) :
    K.derivedVectorSectionsEquiv n
      (((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).rightDerived n).map
        a.vectorSheafMap x) = moduleCohomologyMap n a.moduleMap (L.derivedVectorSectionsEquiv n x) := by
  have h := ConcreteCategory.congr_hom
    ((moduleCohomologyForgetComparison (TopCat.of M) ℂ n).hom.naturality a.vectorSheafMap) x
  simp only [Functor.comp_map, ConcreteCategory.comp_apply, a.forget_vectorSheafMap] at h
  exact h

theorem cechCohomologyEquiv_naturality [CompactSpace M] [NormalSpace M]
    (a : L.Hom K) (n : ℕ) (x : L.cechGroup n) :
    K.cechCohomologyEquiv n
      ((cechCohomology (TopCat.of M) (ModuleCat.{0} ℂ) n).map a.vectorSheafMap.hom x) =
      moduleCohomologyMap n a.moduleMap (L.cechCohomologyEquiv n x) := by
  have h := ConcreteCategory.congr_hom
    ((cechCohomologyIsoRightDerivedΓ n).hom.naturality a.vectorSheafMap) x
  simp only [Functor.comp_map, ConcreteCategory.comp_apply] at h
  change K.derivedVectorSectionsEquiv n
    ((cechCohomologyIsoRightDerivedΓ n).hom.app K.sheaf
      ((cechCohomology (TopCat.of M) (ModuleCat.{0} ℂ) n).map a.vectorSheafMap.hom x)) = _
  change (cechCohomologyIsoRightDerivedΓ n).hom.app K.sheaf
      ((cechCohomology (TopCat.of M) (ModuleCat.{0} ℂ) n).map a.vectorSheafMap.hom x) = _ at h
  rw [h]
  exact derivedVectorSectionsEquiv_naturality a n _

end ComplexGeometry.LineCocycle
