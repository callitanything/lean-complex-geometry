module

public import ComplexGeometryHRR.RelativeClass
public import ComplexGeometry.Surface.Orientation.Coordinates
public import AtiyahSinger.Topology.LocalHomologyChart
import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Read the map of relative chains on the local homology of the core. -/

noncomputable section
open CategoryTheory AtiyahSinger TauCeti Topology
namespace IndexInterop

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem local_natural (f : C(X,Y)) {A : Set X} {B : Set Y}
    (hf : f ⁻¹' B ⊆ A) (n : ℕ)
    (u : relativeSingularHomology ℤ Aᶜ n) :
    (relativeHomologyIso ℤ Bᶜ n).hom
      (relativeSingularHomologyMap ℤ f
        (show Set.MapsTo f Aᶜ Bᶜ from fun _ hx hy ↦ hx (hf hy)) n u) =
    localHomologyMap (singularCoefficient ℤ) f hf n
      ((relativeHomologyIso ℤ Aᶜ n).hom u) := by
  have h := relative_natural ℤ f (show Set.MapsTo f Aᶜ Bᶜ from fun _ hx hy ↦ hx (hf hy))
  have g := congrArg (fun p ↦ HomologicalComplex.homologyMap p n) h
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at g
  rw [localHomologyMap_def]
  exact ConcreteCategory.congr_hom g u

theorem local_open [T2Space X] (U : Set X) (hU : IsOpen U) (x : U) (d : ℕ)
    (z : relativeSingularHomology ℤ ({x.val}ᶜ : Set X) d)
    (c : LocalOrientation X x.val d)
    (hc : (relativeHomologyIso ℤ ({x.val}ᶜ : Set X) d).hom z = c.val) :
    (relativeHomologyIso ℤ ({x}ᶜ : Set U) d).hom
        ((localHomologyOpenInclusionEquiv U hU x d).symm z) =
      ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv x d).symm c).val := by
  let h := hU.isOpenEmbedding_subtypeVal
  let f : C(U,X) := ⟨Subtype.val, h.continuous⟩
  have hf : f ⁻¹' {x.val} ⊆ {x} := fun _ hx ↦ Subtype.ext hx
  apply (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
    (singularCoefficient ℤ) h x d).toLinearEquiv.injective
  simp only [Iso.toLinearEquiv_apply, localHomologyIsoOfIsOpenEmbedding_hom]
  change localHomologyMap (singularCoefficient ℤ) f hf d _ =
    localHomologyMap (singularCoefficient ℤ) f hf d _
  rw [← local_natural f hf]
  exact (congrArg (relativeHomologyIso ℤ ({x.val}ᶜ : Set X) d).hom
    ((localHomologyOpenInclusionEquiv U hU x d).apply_symm_apply z)).trans
    (hc.trans (h.localHomologyMap_localOrientationEquiv_symm x c hf).symm)

end IndexInterop
