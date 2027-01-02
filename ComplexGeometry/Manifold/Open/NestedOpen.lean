module

import ComplexGeometry.Manifold.Open.OpenInclusion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Identifying an open set inside a larger open set
-/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {X E I : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace I] [ChartedSpace I X]
  (C : ModelWithCorners ℂ E I) {U V : Opens X}

/-- The open subset of `V` cut out by `U`. -/
def openWithin (U V : Opens X) : Opens V :=
  ⟨Subtype.val ⁻¹' (U : Set X), U.isOpen.preimage continuous_subtypeVal⟩

/-- When `U ≤ V`, the extra subtype has no effect on the analytic structure. -/
def openWithinEquiv (h : U ≤ V) : openWithin U V ≃ₘ^∞⟮C,C⟯ U where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    exact (isLocalDiffeomorph_openVal C V).contMDiff.comp
      (isLocalDiffeomorph_openVal C (openWithin U V)).contMDiff
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff (openWithin U V) _).mp
    apply (ContMDiff.subtypeVal_comp_iff V _).mp
    exact (isLocalDiffeomorph_openVal C U).contMDiff

end ComplexGeometry
