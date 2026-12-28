module

public import ComplexGeometry.Manifold.Product.ProductCharts
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.Complex.Basic

/-!
# Swapping factors and rescaling time by a holomorphic unit
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace B] [ChartedSpace D B] {a : B → ℂ} {U : Set B}
  (ho : IsOpen U) (ha : ∀ b ∈ U, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ a b ∧ a b ≠ 0)

include ho ha

theorem isLocalDiffeomorphAt_scaledTime (x : ℂ × B) (hx : x.2 ∈ U) :
    IsLocalDiffeomorphAt (𝓘(ℂ).prod 𝓘(ℂ,D)) (𝓘(ℂ,D).prod 𝓘(ℂ)) ∞
      (fun y : ℂ × B ↦ (y.2,(a y.2)⁻¹ * y.1)) x := by
  let e : PartialDiffeomorph (𝓘(ℂ).prod 𝓘(ℂ,D)) (𝓘(ℂ,D).prod 𝓘(ℂ)) (ℂ × B) (B × ℂ) ∞ :=
    { toPartialEquiv := {
        toFun := fun y ↦ (y.2,(a y.2)⁻¹ * y.1)
        invFun := fun z ↦ (a z.1 * z.2,z.1)
        source := univ ×ˢ U
        target := U ×ˢ univ
        map_source' := fun _ h ↦ ⟨h.2,mem_univ _⟩
        map_target' := fun _ h ↦ ⟨mem_univ _,h.1⟩
        left_inv' := fun y hy ↦ Prod.ext (mul_inv_cancel_left₀ (ha _ hy.2).2 _) rfl
        right_inv' := fun z hz ↦ Prod.ext rfl (inv_mul_cancel_left₀ (ha _ hz.1).2 _) }
      open_source := isOpen_univ.prod ho
      open_target := ho.prod isOpen_univ
      contMDiffOn_toFun := fun y hy ↦
        (contMDiff_snd.contMDiffAt.prodMk
          ((((ha y.2 hy.2).1.comp y contMDiff_snd.contMDiffAt).inv₀ (ha _ hy.2).2).mul
            contMDiff_fst.contMDiffAt)).contMDiffWithinAt
      contMDiffOn_invFun := fun z hz ↦
        ((((ha z.1 hz.1).1.comp z contMDiff_fst.contMDiffAt).mul
          contMDiff_snd.contMDiffAt).prodMk contMDiff_fst.contMDiffAt).contMDiffWithinAt }
  exact e.isLocalDiffeomorphAt _ _ _ ⟨mem_univ _,hx⟩

end ComplexGeometry
