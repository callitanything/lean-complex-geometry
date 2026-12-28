module

public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientScalarEnd
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientScalar
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalCoefficientSection

/-!
# Scaling a constant coefficient on an open subset of the base
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E F : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace F B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ p)
  {P : Type} [AddCommGroup P] (a : P →+ ℂ) {U : Opens B}

attribute [local instance] push_leftExact push_additive enough has_ext

set_option backward.isDefEq.respectTransparency false in
theorem localCoefficientSection_smul (c : ℂ)
    (s : S (constantImage (⟨p, hp.continuous⟩ : C(X, B)) P 1).obj U) :
    localCoefficientSection hp (c • a) U s =
      (show HolomorphicFunction F U from ⟨fun _ ↦ c, contMDiff_const⟩) •
        localCoefficientSection hp a U s := by
  unfold localCoefficientSection
  rw [constantToHolomorphic_smul]
  have he := coefficientSections_scalarEnd hp
    (injectiveResolution (SheafOfModules.unit (holomorphicStructureSheaf E X)))
    (injectiveResolution (holomorphicAdditiveSheaf E X)) (constantToHolomorphic E X a) U s c
  exact he

end ComplexGeometry
