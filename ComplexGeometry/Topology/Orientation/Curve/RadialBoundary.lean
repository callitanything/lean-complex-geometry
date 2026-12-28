module

public import ComplexGeometry.Topology.Excision.ChartExcision
public import ComplexGeometry.Topology.Orientation.Curve.ChartBoundary

/-!
# Computing the local boundary on a smaller patch

The patch need not itself be a coordinate disc. Its image in local
homology suffices for the comparison.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Metric TauCeti

namespace ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X]
  (e : OpenPartialHomeomorph X ℂ) {x : X} (hx : x ∈ e.source)
  {D : Set X} (hs : D ⊆ e.source)

/-- The map obtained by centering and normalizing a coordinate on the punctured patch. -/
def radialChart : C((Subtype.val ⁻¹' ({x}ᶜ : Set X) : Set D), Circle) :=
  (complSingletonHomotopyEquivSphere (e x)).toFun.comp
    (TopPair.Hom.snd (chartPairMap e hx hs)).hom

theorem radialChart_apply (z : (Subtype.val ⁻¹' ({x}ᶜ : Set X) : Set D)) :
    (radialChart e hx hs z : ℂ) = ‖e z.val.val - e x‖⁻¹ • (e z.val.val - e x) := by
  erw [radialChart, ContinuousMap.comp_apply, coe_complSingletonHomotopyEquivSphere_apply,
    chartPairMap_snd_apply]

variable [T1Space X]

@[reassoc]
theorem chartBoundary_excisionMap :
    TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) D {x}ᶜ)
        integerCoefficients.{0} 2 ≫ (chartBoundary e hx).hom =
      (TopPair.interPair (X := TopCat.of X) D {x}ᶜ).singularHomologyδ
        integerCoefficients.{0} 2 1 rfl ≫
        ((singularHomologyFunctor (ModuleCat ℤ) 1).obj integerCoefficients.{0}).map
          (TopCat.ofHom (radialChart e hx hs)) := by
  rw [chartBoundary_hom, ← chartPairMap_homology_assoc e hx hs]
  erw [← Category.assoc, ← TopPair.singularHomologyδ_naturality integerCoefficients.{0}
    (chartPairMap e hx hs) 2 1 rfl, Category.assoc]
  let F := (singularHomologyFunctor (ModuleCat ℤ) 1).obj integerCoefficients.{0}
  exact ((TopPair.interPair (X := TopCat.of X) D {x}ᶜ).singularHomologyδ
    integerCoefficients.{0} 2 1 rfl ≫= (F.map_comp (TopPair.Hom.snd (chartPairMap e hx hs))
      (TopCat.ofHom (complSingletonHomotopyEquivSphere (e x)).toFun)).symm)

theorem chartBoundary_excisionMap_apply
    (t : ((TopPair.interPair (X := TopCat.of X) D {x}ᶜ).singularHomology
      integerCoefficients.{0} 2 : ModuleCat.{0} ℤ)) :
    (chartBoundary e hx).hom (TopPair.singularHomologyMap
        (TopPair.excisionMap (X := TopCat.of X) D {x}ᶜ) integerCoefficients.{0} 2 t) =
      FirstHomology.map (radialChart e hx hs)
        ((TopPair.interPair (X := TopCat.of X) D {x}ᶜ).singularHomologyδ
          integerCoefficients.{0} 2 1 rfl t) :=
  ConcreteCategory.congr_hom (chartBoundary_excisionMap e hx hs) t

end ComplexGeometry.Singular
