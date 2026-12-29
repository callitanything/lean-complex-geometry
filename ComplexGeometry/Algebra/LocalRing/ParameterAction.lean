module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Specialization of a free module at a principal maximal ideal
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]
  (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- Multiplication by the parameter, considered over the ground field. -/
abbrev parameterAction (t : R) : M →ₗ[k] M :=
  (LinearMap.lsmul R M t).restrictScalars k

variable {k M} {I : Type*} [Fintype I] (e : Basis I R M)
  (ε : R →ₐ[k] k)

/-- Evaluate all the coordinates of a finite free module at the residue map. -/
def basisSpecialization : M →ₗ[k] (I → k) :=
  LinearMap.pi fun j ↦ ε.toLinearMap.comp ((e.coord j).restrictScalars k)

theorem basisSpecialization_apply (m : M) (j : I) :
    basisSpecialization e ε m j = ε (e.equivFun m j) := rfl

theorem surjective_basisSpecialization : Surjective (basisSpecialization e ε) := by
  intro v
  refine ⟨e.equivFun.symm (fun j ↦ algebraMap k R (v j)),?_⟩
  funext j
  rw [basisSpecialization_apply,LinearEquiv.apply_symm_apply]
  exact ε.commutes (v j)

theorem ker_basisSpecialization {t : R} (ht : ∀ u, t ∣ u ↔ ε u = 0) :
    (basisSpecialization e ε).ker = (parameterAction k M t).range := by
  ext m
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro h
    have hd (j : I) : t ∣ e.equivFun m j :=
      (ht _).mpr (congrFun h j)
    choose v hv using hd
    refine ⟨e.equivFun.symm v,e.equivFun.injective ?_⟩
    change e.equivFun (t • e.equivFun.symm v) = _
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact funext fun j ↦ (hv j).symm
  · rintro ⟨v,rfl⟩
    funext j
    rw [basisSpecialization_apply]
    change ε (e.equivFun (t • v) j) = 0
    rw [map_smul, Pi.smul_apply]
    exact (ht _).mp (dvd_mul_right t _)

end ComplexGeometry
