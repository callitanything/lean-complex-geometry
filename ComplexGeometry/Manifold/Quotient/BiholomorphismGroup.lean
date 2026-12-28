module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The group of biholomorphic self-maps
-/

@[expose] public noncomputable section

open scoped Manifold ContDiff

namespace ComplexGeometry

/-- Homeomorphisms holomorphic in both directions, with composition as product. -/
def biholomorphismGroup (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] : Subgroup (X ≃ₜ X) where
  carrier := {f | ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f ∧ ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ f.symm}
  one_mem' := ⟨contMDiff_id, contMDiff_id⟩
  mul_mem' := fun {_ _} hf hg ↦ ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' := fun {_} hf ↦ ⟨hf.2, hf.1⟩

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X]

def biholomorphismEquiv : biholomorphismGroup E X ≃ (X ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ X) where
  toFun f := ⟨f.val.toEquiv, f.property.1, f.property.2⟩
  invFun f := ⟨f.toHomeomorph, f.contMDiff, f.symm.contMDiff⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem biholomorphismEquiv_apply (g : biholomorphismGroup E X) (x : X) :
    biholomorphismEquiv g x = g.val x := rfl

end ComplexGeometry
