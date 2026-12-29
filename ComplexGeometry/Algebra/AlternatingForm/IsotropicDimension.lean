module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A dimension bound for pairwise orthogonal isotropic vectors
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
  {B : LinearMap.BilinForm K W} {ι : Type*} {v : ι → W}

/-- For right orthogonality, both orders are included in the hypothesis. -/
theorem span_le_orthogonal_of_pairwise_zero (h : ∀ i j, B (v i) (v j) = 0) :
    Submodule.span K (range v) ≤ B.orthogonal (Submodule.span K (range v)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have hi : Submodule.span K (range v) ≤ LinearMap.ker (B.flip (v j)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i j
  exact fun _ hx ↦ hi hx

theorem twice_card_le_finrank_of_pairwise_zero [FiniteDimensional K W] [Fintype ι]
    (hb : B.Nondegenerate) (h : ∀ i j, B (v i) (v j) = 0) (hv : LinearIndependent K v) :
    2 * Fintype.card ι ≤ finrank K W := by
  have hd := Submodule.finrank_mono (span_le_orthogonal_of_pairwise_zero h)
  rw [LinearMap.BilinForm.finrank_orthogonal hb, finrank_span_eq_card hv] at hd
  omega

end ComplexGeometry
