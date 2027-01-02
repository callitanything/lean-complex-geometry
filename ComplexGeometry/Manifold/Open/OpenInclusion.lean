module

import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
import ComplexGeometry.Manifold.Product.ProductCharts
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Open inclusions in the original manifold model
-/

public section

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E F I J X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace I] [TopologicalSpace J] [TopologicalSpace X] [ChartedSpace I X]
  [TopologicalSpace Y] [ChartedSpace J Y] (C : ModelWithCorners ℂ E I) (A : ModelWithCorners ℂ F J)

theorem isLocalDiffeomorph_openVal (U : Opens X) :
    IsLocalDiffeomorph C C ∞ (Subtype.val : U → X) := by
  intro x
  let : Nonempty U := ⟨x⟩
  let i : U → X := Subtype.val
  let e := invFun i
  have hl : LeftInverse e i := leftInverse_invFun Subtype.val_injective
  have hr (x : X) (hx : x ∈ U) : i (e x) = x := invFun_eq ⟨⟨x, hx⟩, rfl⟩
  let d : PartialDiffeomorph C C X U ∞ :=
    { toPartialEquiv :=
        { toFun := e
          invFun := i
          source := U
          target := univ
          map_source' := fun _ _ ↦ trivial
          map_target' := fun x _ ↦ x.property
          left_inv' := hr
          right_inv' := fun x _ ↦ hl x }
      open_source := U.isOpen
      open_target := isOpen_univ
      contMDiffOn_toFun := by
        intro x hx
        apply ContMDiffAt.contMDiffWithinAt
        apply (ContMDiffAt.subtypeVal_comp_iff U e x).mp
        apply contMDiffAt_id.congr_of_eventuallyEq
        filter_upwards [U.isOpen.mem_nhds hx] with y hy
        exact hr y hy
      contMDiffOn_invFun := contMDiff_subtypeVal.contMDiffOn }
  exact d.symm.isLocalDiffeomorphAt _ _ _ (by trivial)

theorem isLocalDiffeomorph_prod_openInclusion {U V : Opens X} (h : V ≤ U) :
    IsLocalDiffeomorph (A.prod C) (A.prod C) ∞
      (fun z : Y × V ↦ (z.1, (⟨z.2.val, h z.2.property⟩ : U))) := by
  have hp (W : Opens X) : IsLocalDiffeomorph (A.prod C) (A.prod C) ∞
      (fun z : Y × W => (z.1, z.2.val)) := by
    exact isLocalDiffeomorph_prod (Diffeomorph.refl A Y ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_openVal C W)
  apply isLocalDiffeomorph_of_lift_models (hp U) (hp V)
  · exact continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)
  · rfl

end ComplexGeometry
