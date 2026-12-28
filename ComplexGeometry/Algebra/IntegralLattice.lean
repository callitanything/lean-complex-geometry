module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Perfect pairings on the quotient by torsion
-/

@[expose] public noncomputable section

open Function Module

namespace ComplexGeometry

variable {R A : Type*} [CommRing R] [IsDomain R] [AddCommGroup A] [Module R A]
  (B : LinearMap.BilinForm R A)

theorem torsion_le_ker_pairing : Submodule.torsion R A ≤ LinearMap.ker B := by
  intro x hx
  obtain ⟨r,hr⟩ := (Submodule.mem_torsion_iff (R := R) x).mp hx
  have he : r.val • x = 0 := hr
  apply LinearMap.mem_ker.mpr
  ext y
  have h : B (r.val • x) y = 0 := by rw [he, map_zero, LinearMap.zero_apply]
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (nonZeroDivisors.coe_ne_zero r)

/-- The pairing induced on the torsion-free quotient. -/
def pairingModTorsion : LinearMap.BilinForm R (A ⧸ Submodule.torsion R A) :=
  B.liftQ₂ _ _ (torsion_le_ker_pairing B) (torsion_le_ker_pairing B.flip)

theorem pairingModTorsion_mk (x y : A) :
    pairingModTorsion B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  rfl

theorem pairingModTorsion_symmetric (hs : B.IsSymm) : (pairingModTorsion B).IsSymm := by
  constructor
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y => exact hs.eq x y

theorem pairingModTorsion_surjective (hb : Surjective B) :
    Surjective (pairingModTorsion B) := by
  intro g
  obtain ⟨x,hx⟩ := hb (g.comp (Submodule.torsion R A).mkQ)
  refine ⟨Submodule.Quotient.mk x, ?_⟩
  apply LinearMap.ext
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ y => exact DFunLike.congr_fun hx y

variable [IsPrincipalIdealRing R] [Module.Finite R A]

theorem pairingModTorsion_bijective (hs : B.IsSymm) (hb : Surjective B) :
    Bijective (pairingModTorsion B) := by
  have hu := pairingModTorsion_surjective B hb
  refine ⟨?_,hu⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply (Module.forall_dual_apply_eq_zero_iff R x).mp
  intro g
  obtain ⟨y,rfl⟩ := hu g
  rw [(pairingModTorsion_symmetric B hs).eq, hx, LinearMap.zero_apply]

theorem ker_pairing_eq_torsion (hs : B.IsSymm) (hb : Surjective B) :
    LinearMap.ker B = Submodule.torsion R A := by
  refine le_antisymm ?_ (torsion_le_ker_pairing B)
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (pairingModTorsion_bijective B hs hb).1
  rw [map_zero]
  apply LinearMap.ext
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ y => exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y

end ComplexGeometry
