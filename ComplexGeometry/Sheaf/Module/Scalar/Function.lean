module

public import ComplexGeometry.Sheaf.Module.Scalar.Basic
public import ComplexGeometry.Sheaf.Module.Tensor.Maps

/-!
# Multiplication by a function on the whole space

Constants give the endomorphisms used for the complex structure. In a tensor
product a function may be moved between the factors.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

open HolomorphicModule

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

variable (A) in
/-- Multiplication by a function on the whole space. -/
def functionEnd (f : HolomorphicFunction E (⊤ : Opens M)) : A ⟶ A :=
  ofSections A (fun U ↦ LinearMap.lsmul (HolomorphicFunction E U) (onOpen A U)
    (holomorphicRestrict (E := E) (le_top : U ≤ ⊤) f)) fun h a ↦
      (restrict A h).map_smulₛₗ (holomorphicRestrict (E := E) le_top f) a

theorem functionEnd_app (f : HolomorphicFunction E (⊤ : Opens M)) {U : Opens M} (a : onOpen A U) :
    (functionEnd A f).val.app (op U) a = holomorphicRestrict (E := E) (le_top : U ≤ ⊤) f • a := rfl

theorem functionEnd_const (c : ℂ) :
    functionEnd A (⟨fun _ ↦ c,contMDiff_const⟩ : HolomorphicFunction E (⊤ : Opens M)) =
      scalarEnd A c := rfl

theorem moduleTensorMap_functionEnd_left (f : HolomorphicFunction E (⊤ : Opens M)) :
    moduleTensorMap (functionEnd A f) (𝟙 B) = functionEnd (moduleTensor A B) f :=
  moduleTensor_hom_ext fun _ a b ↦ (moduleTensorMap_sectionTensor _ _ a b).trans
    (smul_sectionTensor _ a b)

theorem moduleTensorMap_functionEnd_right (f : HolomorphicFunction E (⊤ : Opens M)) :
    moduleTensorMap (𝟙 A) (functionEnd B f) = functionEnd (moduleTensor A B) f :=
  moduleTensor_hom_ext fun _ a b ↦ (moduleTensorMap_sectionTensor _ _ a b).trans
    (sectionTensor_smul _ a b)

/-- The case of a constant, on the left. -/
theorem moduleTensorMap_scalarEnd_left (c : ℂ) :
    moduleTensorMap (scalarEnd A c) (𝟙 B) = scalarEnd (moduleTensor A B) c :=
  moduleTensorMap_functionEnd_left (⟨fun _ ↦ c,contMDiff_const⟩ : HolomorphicFunction E _)

/-- The case of a constant, on the right. -/
theorem moduleTensorMap_scalarEnd_right (c : ℂ) :
    moduleTensorMap (𝟙 A) (scalarEnd B c) = scalarEnd (moduleTensor A B) c :=
  moduleTensorMap_functionEnd_right (⟨fun _ ↦ c,contMDiff_const⟩ : HolomorphicFunction E _)

end ComplexGeometry
