module

public import TauCeti.Topology.Sheaves.Cohomology.Cech
public import TauCeti.Topology.Sheaves.Cohomology.Forget
public import ComplexGeometry.LineBundle.Cohomology.Basic

/-!
# The complex cohomology of a line and its cover-colimit Čech cohomology

The module structure comes from constant holomorphic functions. The
comparison with the underlying additive sheaf respects that action.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite TauCeti.Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.LineCocycle
variable {E ι : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  (L : LineCocycle E M ι) [CompactSpace M] [NormalSpace M] (n : ℕ)

/-- Čech cohomology of the vector sheaf of a holomorphic line. -/
abbrev cechGroup := (cechCohomology (TopCat.of M) (ModuleCat.{0} ℂ) n).obj L.sheaf.obj

/-- Derived global sections over the constant field of scalars. -/
abbrev derivedVectorSections :=
  ((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).rightDerived n).obj L.sheaf

omit [CompactSpace M] [NormalSpace M] in
theorem forget_smul_id (c : ℂ) :
    (sheafCompose (Opens.grothendieckTopology (TopCat.of M))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map (c • 𝟙 L.sheaf) =
      additiveSheafMap (scalarEnd L.moduleSheaf c) := by
  ext U s
  rfl

def derivedVectorSectionsEquiv :
    L.derivedVectorSections n ≃ₗ[ℂ] L.cohomology n := by
  let f := (moduleCohomologyForgetComparison (TopCat.of M) ℂ n).hom.app L.sheaf
  let q : L.derivedVectorSections n →ₗ[ℂ] L.cohomology n :=
    { toFun := ConcreteCategory.hom f
      map_add' := by
        intro x y
        exact map_add (ConcreteCategory.hom f) x y
      map_smul' := by
        intro c x
        have h := moduleCohomologyForgetComparison_hom_app_smul n L.sheaf c x
        rw [forget_smul_id L c] at h
        exact h }
  exact LinearEquiv.ofBijective q (ConcreteCategory.bijective_of_isIso f)

def cechCohomologyEquiv :
    L.cechGroup n ≃ₗ[ℂ] L.cohomology n := by
  exact ((cechCohomologyIsoRightDerivedΓ n).app L.sheaf).toLinearEquiv.trans
    (L.derivedVectorSectionsEquiv n)

end ComplexGeometry.LineCocycle
