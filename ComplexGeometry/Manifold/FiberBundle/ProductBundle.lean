module

public import ComplexGeometry.Manifold.FiberBundle.Basic
public import ComplexGeometry.Manifold.Product.ComplexProductModel

/-!
# The holomorphic product bundle in the ordinary product model
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

variable (W D F B : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [TopologicalSpace F] [ChartedSpace W F]
  [TopologicalSpace B] [ChartedSpace D B]

attribute [local instance] productCharts

/-- The second projection from a product with nonempty fiber is a holomorphic fiber bundle. -/
theorem isHolomorphicFiberBundle_product_snd [Nonempty F] :
    IsHolomorphicFiberBundle (W × D) D W F (Prod.snd : F × B → B) := by
  refine ⟨contMDiff_product_snd, fun b ↦ ⟨(Classical.arbitrary F,b),rfl⟩, fun b ↦ ?_⟩
  let e : (F × B) ≃ₘ⟮𝓘(ℂ,W × D),𝓘(ℂ,D).prod 𝓘(ℂ,W)⟯ (B × F) :=
    { toEquiv := Equiv.prodComm F B
      contMDiff_toFun := contMDiff_product_snd.prodMk contMDiff_product_fst
      contMDiff_invFun := by
        rw [modelWithCornersSelf_prod]
        exact contMDiff_snd.prodMk contMDiff_fst }
  let t : PartialDiffeomorph 𝓘(ℂ,W × D) (𝓘(ℂ,D).prod 𝓘(ℂ,W)) (F × B) (B × F) ∞ :=
    { toPartialEquiv := (Equiv.prodComm F B).toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := e.contMDiff.contMDiffOn
      contMDiffOn_invFun := e.symm.contMDiff.contMDiffOn }
  refine ⟨univ,isOpen_univ,mem_univ _,t,rfl,?_,fun _ _ ↦ rfl⟩
  exact (univ_prod_univ).symm

end ComplexGeometry
