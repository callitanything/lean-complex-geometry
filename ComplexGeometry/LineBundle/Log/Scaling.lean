module

public import ComplexGeometry.LineBundle.Log.Basic
public import ComplexGeometry.Manifold.Product.ComplexProductModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Scaling a holomorphic logarithm of transition functions on a product
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.LogAtlas

open ANNS.LineClass

attribute [local instance] productCharts isManifold_product

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} (u : L.LogAtlas)

private theorem exp_contMDiff :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun w : ℂ ↦ Complex.exp (w * period)) :=
  ((Complex.contDiff_exp (𝕜 := ℂ)).comp
    ((contDiff_id : ContDiff ℂ ∞ (fun w : ℂ ↦ w)).mul contDiff_const)).contMDiff

/-- On the slice at time one the atlas is a refinement of the original
line. The reversed indices agree with the convention for an additive lift. -/
def scaling : LineCocycle (E × ℂ) (X × ℂ) X where
  domain i := Opens.comap ⟨Prod.fst,continuous_fst⟩ (u.U i)
  indexAt := Prod.fst
  mem_domain p := u.mem p.1
  factor i j p := (Exp (p.2 * u.log j i p.1)).val
  regular := by
    intro i j
    have hf := contMDiff_product_fst (F := E) (X := X) (D := ℂ) (B := ℂ)
    have hg := contMDiff_product_snd (F := E) (X := X) (D := ℂ) (B := ℂ)
    apply exp_contMDiff.comp_contMDiffOn
      (hg.contMDiffOn.mul ((u.regular j i).comp hf.contMDiffOn _))
    exact fun _ h ↦ ⟨h.2,h.1⟩
  self i p hi := by
    have h := u.add i i i p.1 hi hi hi
    have hz : u.log i i p.1 = 0 := by linear_combination h
    rw [hz, mul_zero, exp_zero]
    rfl
  comp i j k p hi hj hk := by
    rw [← Units.val_mul, ← exp_add, ← mul_add, u.add k j i p.1 hk hj hi]

end ComplexGeometry.LineCocycle.LogAtlas
