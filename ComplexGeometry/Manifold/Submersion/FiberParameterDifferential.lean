module

import ComplexGeometry.Manifold.Chart.IdentifiedModels
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Manifold.Product.ComplexProductModel
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Injectivity from a base projection and an immersed fiber parameter
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B]

theorem injective_mfderiv_of_projection {p : X → B} {q : ℂ × B → X} {t : ℂ} {b : B}
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p (q (t,b)))
    (hq : ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) ∞ q (t,b))
    (he : p ∘ q =ᶠ[𝓝 (t,b)] Prod.snd)
    (hi : Injective (modelDifferential ℂ E (fun s ↦ q (s,b)) t)) :
    Injective (mfderiv (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) q (t,b)) := by
  let L : (ℂ × D) →L[ℂ] E := mfderiv (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) q (t,b)
  have hs := he.mfderiv_eq (I := 𝓘(ℂ).prod 𝓘(ℂ,D)) (I' := 𝓘(ℂ,D))
  rw [mfderiv_comp _ (hp.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)),
    mfderiv_snd] at hs
  have h₁ (z : ℂ × D) : modelDifferential E D p (q (t,b)) (L z) = z.2 :=
    DFunLike.congr_fun hs z
  have hi' : Injective (modelDifferential ℂ E (q ∘ fun s ↦ (s,b)) t) := hi
  unfold modelDifferential at hi'
  rw [mfderiv_comp (f := fun s ↦ (s,b)) t (hq.mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const),mfderiv_prod_left] at hi'
  change Injective L
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨u,v⟩ hz
  have hv : v = 0 := (h₁ _).symm.trans (by rw [hz,map_zero])
  subst v
  have hu : u = 0 := hi' (show L (u,0) = L (0,0) from hz.trans (map_zero L).symm)
  rw [hu]
  rfl

theorem isLocalDiffeomorphAt_of_fiber_parameter [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
    [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,D) ∞ B] (e : E ≃ₗ[ℂ] ℂ × D)
    {p : X → B} {q : ℂ × B → X} {t : ℂ} {b : B}
    (hp : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ p (q (t,b)))
    (hq : ∀ᶠ y in 𝓝 (t,b), ContMDiffAt (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) ∞ q y)
    (he : p ∘ q =ᶠ[𝓝 (t,b)] Prod.snd)
    (hi : Injective (modelDifferential ℂ E (fun s ↦ q (s,b)) t)) :
    IsLocalDiffeomorphAt (𝓘(ℂ).prod 𝓘(ℂ,D)) 𝓘(ℂ,E) ∞ q (t,b) := by
  have hinj := injective_mfderiv_of_projection hp hq.self_of_nhds he hi
  let := productCharts ℂ D ℂ B
  let := isManifold_product (F := ℂ) (D := D) (X := ℂ) (B := B)
  rw [← modelWithCornersSelf_prod] at hq hinj ⊢
  exact isLocalDiffeomorphAt_of_injective_mfderiv_models e hq hinj

end ComplexGeometry
