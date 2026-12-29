module

public import ComplexGeometry.Algebra.AlternatingForm.PlaneArea

/-!
# Two covectors and an ordered area form
-/

@[expose] public noncomputable section

namespace ComplexGeometry

open Module

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (e : Basis (Fin 2) ℂ E)
  (p q : E →ₗ[ℂ] ℂ)

/-- Coefficient of the wedge in the ordered basis `e`. -/
def planeWedge : ℂ := p (e 0) * q (e 1) - p (e 1) * q (e 0)

theorem planeWedge_swap : planeWedge e q p = -planeWedge e p q := by
  unfold planeWedge
  ring

theorem planeWedge_apply (v w : E) :
    p v * q w - p w * q v = planeWedge e p q * planeArea e v w := by
  have he (r : E →ₗ[ℂ] ℂ) (u : E) :
      r u = e.coord 0 u * r (e 0) + e.coord 1 u * r (e 1) := by
    simpa only [Fin.sum_univ_two,map_add,map_smul,smul_eq_mul,Basis.coord_apply] using
      congrArg r (e.sum_repr u).symm
  rw [he p v,he q w,he p w,he q v]
  unfold planeWedge planeArea
  ring

theorem planeWedge_comp (T : E →ₗ[ℂ] E) :
    planeWedge e (p.comp T) (q.comp T) = LinearMap.det T * planeWedge e p q := by
  have he : planeArea e (e 0) (e 1) = 1 := by simp [planeArea,Basis.coord_apply]
  change p (T (e 0)) * q (T (e 1)) - p (T (e 1)) * q (T (e 0)) = _
  rw [planeWedge_apply e, planeArea_map, he, mul_one, mul_comm]

theorem planeWedge_eq_zero_iff :
    planeWedge e p q = 0 ↔ ∀ v w, p v * q w = p w * q v := by
  refine ⟨fun h v w ↦ sub_eq_zero.mp ?_,fun h ↦ sub_eq_zero.mpr (h _ _)⟩
  rw [planeWedge_apply e,h,zero_mul]

theorem planeWedge_coord : planeWedge e (e.coord 0) (e.coord 1) = 1 := by
  simp [planeWedge,Basis.coord_apply]

end ComplexGeometry
