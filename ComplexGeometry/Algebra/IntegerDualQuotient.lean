module

public import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Integral linear forms on the quotient by torsion
-/

public section

open Module

namespace ComplexGeometry

variable (G : Type*) [AddCommGroup G]

theorem bijective_integerDual_quotient :
    Function.Bijective (fun f : (G ⧸ Submodule.torsion ℤ G) →ₗ[ℤ] ℤ ↦
      f.comp (Submodule.torsion ℤ G).mkQ) := by
  constructor
  · intro f g hfg
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := (Submodule.torsion ℤ G).mkQ_surjective x
    exact LinearMap.congr_fun hfg y
  · intro f
    have hk : Submodule.torsion ℤ G ≤ LinearMap.ker f := by
      intro x hx
      obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff (R := ℤ) x).mp hx
      change (a : ℤ) • x = 0 at ha
      have ha0 : (a : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
      have hprod : (a : ℤ) • f x = 0 := by
        simpa only [map_smul, map_zero] using congrArg f ha
      exact (smul_eq_zero.mp hprod).resolve_left ha0
    exact ⟨(Submodule.torsion ℤ G).liftQ f hk, (Submodule.torsion ℤ G).liftQ_mkQ f hk⟩

theorem integerDual_torsionQuotient_equiv :
    Nonempty (((G ⧸ Submodule.torsion ℤ G) →ₗ[ℤ] ℤ) ≃+ (G →ₗ[ℤ] ℤ)) := by
  let φ : ((G ⧸ Submodule.torsion ℤ G) →ₗ[ℤ] ℤ) →+ (G →ₗ[ℤ] ℤ) :=
    { toFun := fun f ↦ f.comp (Submodule.torsion ℤ G).mkQ
      map_zero' := by ext x; rfl
      map_add' := by intro f g; ext x; rfl }
  exact ⟨AddEquiv.ofBijective φ (bijective_integerDual_quotient G)⟩

end ComplexGeometry
