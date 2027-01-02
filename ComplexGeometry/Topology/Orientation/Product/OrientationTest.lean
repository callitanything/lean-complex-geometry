module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import ComplexGeometry.Surface.Orientation.Coordinates

/-!
# Testing a local homology map in a target coordinate neighborhood
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory AlgebraicTopology Module Filter
open scoped Topology Manifold ContDiff TauCeti.ComplexManifold

universe u v w

namespace ComplexGeometry.Singular

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T1Space X] [T1Space Y] [T1Space Z] {U : Set X} {V : Set Y} {x : X} {y : Y} {z : Z}
  {n : ℕ}

theorem map_orientation_of_test (f : C(X,Y)) (hf : f ⁻¹' {y} ⊆ {x})
    (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U) (hy : y ∈ V)
    (g : C(U,V)) (hg : ∀ u : U, f u = (g u).val)
    (σ : C(V,Z)) (hσ : IsOpenEmbedding σ) (hz : σ ⟨y,hy⟩ = z)
    (hσ' : σ ⁻¹' {z} ⊆ {⟨y,hy⟩}) (hcomp : σ.comp g ⁻¹' {z} ⊆ {⟨x,hx⟩})
    (v : LocalOrientation X x n) (w : LocalOrientation Y y n)
    (he : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (σ.comp g) (S := {⟨x,hx⟩}) (T := {z}) hcomp n
          ((hU.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ n).symm v).val =
        localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) σ (S := {⟨y,hy⟩}) (T := {z}) hσ' n
          ((hV.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨y,hy⟩ n).symm w).val) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) f (S := {x}) (T := {y}) hf n v.val = w.val := by
  let i : C(U,X) := ⟨Subtype.val,continuous_subtypeVal⟩
  let j : C(V,Y) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hi : i ⁻¹' {x} ⊆ {⟨x,hx⟩} := fun _ h ↦ Subtype.ext h
  have hj : j ⁻¹' {y} ⊆ {⟨y,hy⟩} := fun _ h ↦ Subtype.ext h
  have hfg : f.comp i = j.comp g := ContinuousMap.ext hg
  have hgg : g ⁻¹' {⟨y,hy⟩} ⊆ {⟨x,hx⟩} := by
    intro u hu
    apply hcomp
    exact (congrArg σ (show g u = ⟨y,hy⟩ from hu)).trans hz
  have := isIso_localHomologyMap_singleton_of_isOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ))
    σ hσ hz hσ' n
  rw [← localHomologyMap_comp _ g σ hgg hσ',ConcreteCategory.comp_apply] at he
  have hmap := (ConcreteCategory.bijective_of_isIso _).injective he
  rw [← hU.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
    ⟨x,hx⟩ v hi,← ConcreteCategory.comp_apply,localHomologyMap_comp _ i f hi hf]
  simp only [hfg]
  rw [← localHomologyMap_comp _ g j hgg hj,ConcreteCategory.comp_apply,hmap]
  exact hV.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm ⟨y,hy⟩ w hj

end ComplexGeometry.Singular
