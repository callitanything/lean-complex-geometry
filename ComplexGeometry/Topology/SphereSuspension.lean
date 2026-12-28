module

public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# The suspension coordinate on a circle

Write the map on ordinary first homology as a Mayer–Vietoris boundary
followed by equatorial projection. The positive generator on the
zero-sphere has image the negative point minus the positive point.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric TauCeti
open scoped RealInnerProductSpace

universe u v w

namespace ComplexGeometry.Singular

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local instance : HasUniqueDiv E := .of_isTorsionFree ℝ E

/-- The suspension isomorphism with ordinary homology as source. -/
def circleSuspension (p : sphere (0 : E) 1) :
    ((singularHomologyFunctor C 1).obj R).obj (TopCat.of (sphere (0 : E) 1)) ≅
      (reducedSingularHomologyFunctor R 0).obj (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) :=
  ((reducedSingularHomologySuccIso R 0).app _).symm ≪≫ reducedSingularHomologySphereSuccIso R p 0

@[reassoc]
theorem circleSuspension_hom_ι (p : sphere (0 : E) 1) :
    (circleSuspension R p).hom ≫
      (reducedSingularHomologyι R 0).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) =
    TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) 1 0 ≫
      ((singularHomologyFunctor C 0).obj R).map
        (TopCat.ofHom (equatorHomotopyEquiv p).toFun) := by
  rw [circleSuspension, Iso.trans_hom, Iso.symm_hom, reducedSingularHomologySphereSuccIso_hom]
  erw [Category.assoc, Category.assoc, Category.assoc,
    (reducedSingularHomologyι R 0).naturality, TopCat.reducedMayerVietorisδ_comp_ι_assoc]
  erw [← reducedSingularHomologySuccIso_hom, ← Iso.app_hom, Iso.inv_hom_id_assoc]
  rfl

/-- The ordinary first homology coordinate selected by an ordered
orthonormal basis, using the sphere recursion at its last vector. -/
def circleCoordinate (b : OrthonormalBasis (Fin 2) ℝ E) :
    ((singularHomologyFunctor C 1).obj R).obj (TopCat.of (sphere (0 : E) 1)) ≅ R :=
  ((reducedSingularHomologySuccIso R 0).app _).symm ≪≫ reducedSingularHomologySphereIso R b

theorem circleCoordinate_eq (b : OrthonormalBasis (Fin 2) ℝ E) :
    circleCoordinate R b = circleSuspension R ⟨b (Fin.last 1), by simp⟩ ≪≫
      reducedSingularHomologySphereIso R b.orthogonalLast := by
  rw [circleCoordinate, reducedSingularHomologySphereIso_succ, circleSuspension, Iso.trans_assoc]

/-- The map to the ordinary homology of the equator, in the sphere
coordinate and in the Mayer–Vietoris description. -/
theorem circleCoordinate_boundary (b : OrthonormalBasis (Fin 2) ℝ E) :
    let p : sphere (0 : E) 1 := ⟨b (Fin.last 1), by simp⟩
    (circleCoordinate R b).hom ≫ (reducedSingularHomologySphereIso R b.orthogonalLast).inv ≫
      (reducedSingularHomologyι R 0).app (TopCat.of (sphere (0 : (ℝ ∙ (p : E))ᗮ) 1)) =
    TopCat.mayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
      isOpen_compl_singleton isOpen_compl_singleton
      (compl_singleton_union_compl_singleton_neg one_ne_zero p) 1 0 ≫
      ((singularHomologyFunctor C 0).obj R).map
        (TopCat.ofHom (equatorHomotopyEquiv p).toFun) := by
  dsimp only
  rw [circleCoordinate_eq, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc, circleSuspension_hom_ι]

end ComplexGeometry.Singular
