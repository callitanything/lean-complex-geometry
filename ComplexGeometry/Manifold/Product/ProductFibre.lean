module

public import ComplexGeometry.Manifold.Product.ComplexProductModel
public import ComplexGeometry.Fibration.RegularFibre.Basic
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm

/-!
# The fibre of a product family

With the complex structure constructed for a regular level set, the
first projection identifies the fibre biholomorphically with the first
factor. The statement allows arbitrary canonical order.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D X B : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace X] [ChartedSpace F X]
  [TopologicalSpace B] [ChartedSpace D B]
  [IsManifold 𝓘(ℂ, F) ∞ X] [IsManifold 𝓘(ℂ, D) ∞ B]

attribute [local instance] productCharts isManifold_product

variable [FiniteDimensional ℂ F] [FiniteDimensional ℂ D]

variable (F D X) in
/-- The first projection on a fibre of the second projection. -/
def productFibreEquiv (b : B) :
    let A := regularFibreAtlas (LinearEquiv.refl ℂ (F × D))
      (contMDiff_product_snd (F := F) (D := D) (X := X) (B := B)) b (fun x _ ↦ surjective_mfderiv_product_snd x)
    letI := A.chartedSpace
    ↥((Prod.snd : X × B → B) ⁻¹' {b}) ≃ₘ⟮𝓘(ℂ, F), 𝓘(ℂ, F)⟯ X := by
  let A := regularFibreAtlas (LinearEquiv.refl ℂ (F × D))
    (contMDiff_product_snd (F := F) (D := D) (X := X) (B := B)) b
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  let := A.isManifold
  let f : ↥((Prod.snd : X × B → B) ⁻¹' {b}) → X := fun x ↦ x.val.1
  let g : X → ↥((Prod.snd : X × B → B) ⁻¹' {b}) := fun x ↦ ⟨(x, b), rfl⟩
  have hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ f :=
    contMDiff_product_fst.comp A.contMDiff_val
  have hg : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ g :=
    A.contMDiff_iff.mpr (contMDiff_product_incl b)
  let equiv : ↥((Prod.snd : X × B → B) ⁻¹' {b}) ≃ X :=
    ⟨f, g, (by intro x; apply Subtype.ext; exact Prod.ext rfl x.property.symm), (by intro x; rfl)⟩
  exact { toEquiv := equiv, contMDiff_toFun := hf, contMDiff_invFun := hg }

theorem productFibreEquiv_apply (b : B) (x : ↥((Prod.snd : X × B → B) ⁻¹' {b})) :
    productFibreEquiv F D X b x = x.val.1 := by
  rfl

theorem fibreOrder_product_snd (b : B) :
    fibreOrder (LinearEquiv.refl ℂ (F × D)) (contMDiff_product_snd (F := F) (D := D) (X := X) (B := B))
      surjective_mfderiv_product_snd b = canonicalOrder F X := by
  let A := regularFibreAtlas (LinearEquiv.refl ℂ (F × D))
    (contMDiff_product_snd (F := F) (D := D) (X := X) (B := B)) b
    (fun x _ ↦ surjective_mfderiv_product_snd x)
  let := A.chartedSpace
  let := A.isManifold
  let φ := productFibreEquiv F D X b
  change canonicalOrder F ↥((Prod.snd : X × B → B) ⁻¹' {b}) = canonicalOrder F X
  exact Nat.dvd_antisymm (canonicalOrder_dvd_of_localDiffeomorph (fun x ↦ φ.isLocalDiffeomorph x))
    (canonicalOrder_dvd_of_localDiffeomorph (fun x ↦ φ.symm.isLocalDiffeomorph x))

end ComplexGeometry
