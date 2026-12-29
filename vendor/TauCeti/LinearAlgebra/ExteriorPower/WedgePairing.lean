/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/LinearAlgebra/ExteriorPower/WedgePairing.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
-- Private: the exterior algebra basis is used only inside the proof of
-- `Set.powersetCard.sign_mul_sign_compl`.
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Evaluation formulas for wedge products and pairings

Inside the exterior algebra, the wedge product of exterior powers is the algebra product, and the
wedge product of pure exterior products concatenates their vector families. Pairing
`g₀ ∧ ⋯ ∧ gₙ` with `θ ∧ v` expands along the last vector `v` (`pairingDual_ιMulti_wedge`). A
trivialisation in a specified top degree gives the wedge pairing by composing the wedge product
with that trivialisation; the degree transports disappear after identifying the degree with the
finrank, and a wedge pairing is the trivialisation of the exterior-algebra product of its arguments.
In particular, rescaling the trivialisation by `α` rescales the wedge pairing by `α`.
On the exterior-power bases induced by a basis `b`, Mathlib's
`exteriorPower.wedgePairing_basis_exteriorPower` evaluates the wedge pairing of `e_s` and `e_t`.
For the basis-induced trivialisation `b.exteriorPowerFinrankEquiv`, the volume of `b.topVector` is
`1`, so `e_s` and `e_t` pair to the shuffle sign of `s` when `s` and `t` are disjoint and zero
otherwise (`exteriorPower.wedgePairing_exteriorPowerFinrankEquiv_apply`).
The top exterior product `Module.Basis.topVector` of a basis indexed by `Fin n` is the wedge of
the basis vectors, and the shuffle signs of a set of `k` indices and of its complement of `l`
indices multiply to `(-1) ^ (k * l)`. Composing a complementary-degree wedge pairing,
trivialised by a linear map on the top exterior power, with the exterior powers of an endomorphism
scales it by the determinant of that endomorphism.
-/

public section

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k l : ℕ}

/-- Inside the exterior algebra, the wedge product of exterior powers is the algebra product. -/
@[simp]
theorem coe_wedge (x : ⋀[R]^k M) (y : ⋀[R]^l M) :
    (wedge R M k l x y : ExteriorAlgebra R M) = x * y :=
  rfl

/-- The wedge product of pure exterior products concatenates their vector families. -/
@[simp 1100]
theorem wedge_ιMulti (u : Fin k → M) (v : Fin l → M) :
    wedge R M k l (ιMulti R k u) (ιMulti R l v) = ιMulti R (k + l) (Fin.append u v) := by
  apply Subtype.ext
  simp only [coe_wedge, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_mul_ιMulti]

/-- The wedge pairing of `x` and `y` is `vol` of their product in the exterior algebra, read as an
element `z` of the top exterior power. This removes the degree transport `k + l = finrank R M`
built into `exteriorPower.wedgePairing`, so pairings with different splittings of the top degree
can be compared through the exterior algebra. -/
theorem wedgePairing_apply_eq_of_coe_mul_eq (vol : ⋀[R]^(Module.finrank R M) M ≃ₗ[R] R)
    (hkl : k + l = Module.finrank R M) (x : ⋀[R]^k M) (y : ⋀[R]^l M)
    (z : ⋀[R]^(Module.finrank R M) M) (h : (x : ExteriorAlgebra R M) * y = z) :
    wedgePairing vol hkl x y = vol z := by
  -- Evaluating a degree-transported functional only depends on the exterior-algebra element.
  have key : ∀ {d e : ℕ} (hde : e = d) (f : ⋀[R]^e M →ₗ[R] R) (w : ⋀[R]^d M) (w' : ⋀[R]^e M),
      (w : ExteriorAlgebra R M) = w' →
        (Eq.rec (motive := fun d _ ↦ ⋀[R]^d M →ₗ[R] R) f hde) w = f w' := by
    rintro d e rfl f w w' hw
    exact congrArg f (Subtype.ext hw)
  exact key _ _ _ _ (by simpa using h)

/-- The top exterior product of a basis indexed by `Fin n` is the wedge of the basis vectors in
their given order, read in the degree `finrank R M = n`. -/
theorem _root_.Module.Basis.topVector_eq_ιMulti [Nontrivial R] {n : ℕ}
    (h : Module.finrank R M = n) (b : Module.Basis (Fin n) R M) :
    b.topVector = ιMulti R _ (b ∘ finCongr h) := by
  -- The increasing enumeration of `Finset.univ` is the unique order embedding into `Fin n`.
  set s : Set.powersetCard (Fin n) (Module.finrank R M) :=
    ⟨Finset.univ, by simp [Module.finrank_eq_card_basis b]⟩
  have he : Set.powersetCard.ofFinEmbEquiv.symm s = (Fin.castOrderIso h).toOrderEmbedding := by
    refine OrderEmbedding.eq_of_range_eq ?_
    ext i
    simpa using (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).2 (Finset.mem_univ i)
  rw [← b.topVector_eq_exteriorPower s, basis_apply, ιMulti_family, he]
  simp [Function.comp_def]

end exteriorPower

namespace Set.powersetCard

/-- **The shuffle signs of complementary index sets**: for a set `s` of `k` indices whose
complement has `l` indices, `sign s * sign sᶜ = (-1) ^ (k * l)`. The two shuffles differ by moving
the block `sᶜ` past the block `s`. -/
theorem sign_mul_sign_compl {I : Type*} [LinearOrder I] [Fintype I] {k l : ℕ}
    (h : l + k = Fintype.card I) (s : powersetCard I k) :
    powersetCard.sign s * powersetCard.sign (compl h s) = (-1) ^ (k * l) := by
  -- Compare `e_s ∧ e_{sᶜ}` and `e_{sᶜ} ∧ e_s` in the exterior algebra of `I → ℤ`, where they are
  -- `sign s` and `sign sᶜ` times the top basis vector.
  set t := compl h s
  have h' : k + l = Fintype.card I := by omega
  have hst : Disjoint s.val t.val :=
    (disjoint_iff_eq_compl h').2 ((compl h).symm_apply_apply s).symm
  set b := Pi.basisFun ℤ I
  -- Both products of `e_s` and `e_t` are signed copies of the top basis vector `e_univ`.
  have hmul : ∀ {m n : ℕ} (_ : m + n = Fintype.card I) (u : powersetCard I m)
      (v : powersetCard I n) (_ : Disjoint u.val v.val),
      b.ExteriorAlgebra u * b.ExteriorAlgebra v =
        powersetCard.sign u • b.ExteriorAlgebra Finset.univ := fun hmn u v huv ↦ by
    have hunion : (disjUnion huv : Finset I) = Finset.univ :=
      Finset.eq_univ_of_card _ <| by
        rw [coe_disjUnion, Finset.card_disjUnion, mem_iff.1 u.property, mem_iff.1 v.property, hmn]
    rw [ExteriorAlgebra.basis_mul_of_disjoint b u v huv,
      ← sign_eq_permOfDisjoint_sign hmn u v huv, hunion]
  -- Exterior products of degrees `k` and `l` commute up to `(-1) ^ (l * k)`.
  have hcomm : b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      (-1 : ℤˣ) ^ (l * k) • (b.ExteriorAlgebra t * b.ExteriorAlgebra s) := by
    simp only [ExteriorAlgebra.basis_apply_powersetCard, ExteriorAlgebra.ιMulti_family]
    exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℤ) _ _
  rw [hmul h' s t hst, hmul h t s hst.symm, smul_smul] at hcomm
  -- Comparing the coefficients of `e_univ` gives `sign s = (-1) ^ (l * k) * sign t`.
  have hcoef := congrArg (fun x ↦ b.ExteriorAlgebra.repr x Finset.univ) hcomm
  simp only [Units.smul_def, map_zsmul, smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoef
  rw [Units.ext hcoef, mul_assoc, Int.units_mul_self, mul_one, mul_comm]

end Set.powersetCard
