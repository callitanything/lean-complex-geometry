module

import ComplexGeometry.Sheaf.Period.EllipticCurve.SectionDetection
public import ComplexGeometry.Manifold.Product.ComplexProductMap
import ComplexGeometry.Manifold.Product.ProductFiber
import ComplexGeometry.Sheaf.Open.Structure.HolomorphicPullbackComp
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# Detecting degree-one cohomology on the slices of a product
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

attribute [local instance] productCharts isManifold_product

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B]

theorem eq_zero_of_holomorphicFirstPullback_slices (a : X)
    (x : holomorphicCohomology (E × ℂ) (X × B) 1)
    (hf : ∀ b : B, holomorphicCohomologyPullback (contMDiff_product_incl b) 1 x = 0)
    (hb : holomorphicCohomologyPullback (contMDiff_product_section a) 1 x = 0) :
    x = 0 := by
  let p : X × B → B := Prod.snd
  have hp : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ) ∞ p := contMDiff_product_snd
  have hd : ∀ z, Surjective (mfderiv 𝓘(ℂ, E × ℂ) 𝓘(ℂ) p z) :=
    surjective_mfderiv_product_snd
  have hc : ∀ b, IsConnected (p ⁻¹' {b}) := by
    intro b
    let A := regularFiberAtlas (LinearEquiv.refl ℂ (E × ℂ)) hp b (fun z _ ↦ hd z)
    let := A.chartedSpace
    let v := productFiberEquiv E ℂ X b
    let : ConnectedSpace (p ⁻¹' {b}) := v.toHomeomorph.connectedSpace_iff.mpr inferInstance
    exact isConnected_iff_connectedSpace.mpr inferInstance
  apply eq_zero_of_holomorphicFirstPullback_section_fibers (LinearEquiv.refl ℂ (E × ℂ))
    hp hd hc (contMDiff_product_section a) rfl x ?_ hb
  intro b
  let A := regularFiberAtlas (LinearEquiv.refl ℂ (E × ℂ)) hp b (fun z _ ↦ hd z)
  let := A.chartedSpace
  let := A.isManifold
  have hfst : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (fun w : p ⁻¹' {b} ↦ w.val.1) := contMDiff_product_fst.comp A.contMDiff_val
  have he : (fun u : X ↦ (u, b)) ∘ (fun w : p ⁻¹' {b} ↦ w.val.1) = Subtype.val := by
    funext w
    exact Prod.ext rfl w.property.symm
  have hz : holomorphicCohomologyPullback ((contMDiff_product_incl b).comp hfst) 1 x = 0 := by
    calc
      _ = holomorphicCohomologyPullback hfst 1
          (holomorphicCohomologyPullback (contMDiff_product_incl b) 1 x) :=
        holomorphicCohomologyPullback_comp (contMDiff_product_incl b) hfst x
      _ = 0 := by rw [hf b, map_zero]
  simpa only [he] using hz

end ComplexGeometry
