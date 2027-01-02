module

public import ComplexGeometry.Manifold.Product.ComplexProductModel
import ComplexGeometry.Manifold.Product.ProductCharts
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Product maps in the boundaryless complex model
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] productCharts

variable {E F : Type*} {M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

theorem contMDiff_product_section (a : M) :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E × F) ∞ (fun y : N ↦ (a, y)) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk contMDiff_id

theorem contMDiff_product_pair {G P : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace P] [ChartedSpace G P] {f : P → M} {g : P → N}
    (hf : ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, E) ∞ f) (hg : ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, F) ∞ g) :
    ContMDiff 𝓘(ℂ, G) 𝓘(ℂ, E × F) ∞ (fun x ↦ (f x, g x)) := by
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hg

theorem isLocalDiffeomorph_product_snd_map {g : N → N}
    (hg : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ g) :
    IsLocalDiffeomorph 𝓘(ℂ, E × F) 𝓘(ℂ, E × F) ∞ (fun x : M × N ↦ (x.1, g x.2)) := by
  rw [modelWithCornersSelf_prod]
  have hid : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (id : M → M) :=
    fun x ↦ (Diffeomorph.refl 𝓘(ℂ, E) M ∞).isLocalDiffeomorph x
  exact isLocalDiffeomorph_prod hid hg

end ComplexGeometry
