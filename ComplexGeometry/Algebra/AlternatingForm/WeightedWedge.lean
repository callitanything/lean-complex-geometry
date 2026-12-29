module

public import ComplexGeometry.Algebra.AlternatingForm.PlaneWedge

/-!
# A weighted determinant in dimension two
-/

@[expose] public noncomputable section

namespace ComplexGeometry

open Module

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (k : Basis (Fin 2) ℂ E)
  (n s t u : ℂ) (p q r : E →ₗ[ℂ] ℂ)

/-- The first two entries have weight one. The third has weight `n`.
The covectors are ordered as the corresponding entries. -/
def weightedWedge : ℂ :=
  s * planeWedge k q r - t * planeWedge k p r + n * u * planeWedge k p q

theorem weightedWedge_swap :
    weightedWedge k n t s u q p r = -weightedWedge k n s t u p q r := by
  unfold weightedWedge
  rw [planeWedge_swap k p q]
  ring

theorem weightedWedge_comp (T : E →ₗ[ℂ] E) :
    weightedWedge k n s t u (p.comp T) (q.comp T) (r.comp T) =
      T.det * weightedWedge k n s t u p q r := by
  simp only [weightedWedge,planeWedge_comp]
  ring

theorem weightedWedge_change (c d : ℂ) (h : E →ₗ[ℂ] ℂ) :
    weightedWedge k n (c*s) (c*t) (d*u)
        (c • (p + s • h)) (c • (q + t • h)) (d • (r + (n*u) • h)) =
      c^2 * d * weightedWedge k n s t u p q r := by
  simp only [weightedWedge,planeWedge,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  ring

end ComplexGeometry
