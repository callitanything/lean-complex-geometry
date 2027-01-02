module

public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import ComplexGeometry.Topology.Homology.Singular.SimplicialChains
import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold

/-!
# Top-degree evaluation with arbitrary abelian coefficients

Use cap product and the augmentation of zeroth homology to handle
integer coefficients as well as divisible coefficient groups.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology TauCeti Module

namespace ComplexGeometry

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {n : ℕ} (o : HomologicalOrientation M E n) (hd : finrank ℝ E = n)
  (A : ModuleCat.{0} ℤ)

/-- Evaluation in top degree is a bijection for a compact connected
oriented manifold, with no injectivity assumption on the coefficients. -/
theorem bijective_evalFundamentalClass [ConnectedSpace M] :
    Function.Bijective (o.evalFundamentalClass hd A (ContinuousMap.id M)) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have h := (ConcreteCategory.bijective_of_isIso ((TopCat.of M).singularHomology₀ε A)).comp
    (o.bijective_singularCapAddHom_fundamentalClass hd A n 0 rfl)
  convert h using 1
  funext α
  rw [HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.mapFundamentalClass_id]
  erw [Function.comp_apply, TopCat.singularCapAddHom_apply]
  exact (ConcreteCategory.congr_hom
    (TopCat.singularCap_comp_singularHomology₀ε (TopCat.of M) ℤ n rfl α)
    (o.fundamentalClass hd)).symm

/-- Top cohomology identified with the coefficient group by evaluation. -/
def topCohomologyEquiv [ConnectedSpace M] :
    (TopCat.of M).singularCohomology Singular.integerCoefficients.{0} ℤ A n ≃ₗ[ℤ] A :=
  LinearEquiv.ofBijective _ (bijective_evalFundamentalClass o hd A)

end ComplexGeometry
