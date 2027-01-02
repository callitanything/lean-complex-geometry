module

import ComplexGeometry.Analysis.Jet.AlgebraicIndependence
public import ComplexGeometry.Analysis.Jet.Selection
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The transcendence degree bounds the number of attained exponents
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Radial

open Algebra Polynomial

variable {ι V A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]
  {d k : ℕ} {F : V → (ι → ℂ) → ℂ}

/-- Count possible exponents even when a local system has a kernel.
The shift by one comes from the common positive degree. -/
theorem indices_bound_of_trdeg (m : MonomialOrder ι) (N : ℕ) (hd : 0 < d)
    (x : V → A) (φ : (ι → ℂ) → A →ₐ[ℂ] ℂ[X])
    (hφ : ∀ v s, φ v (x s) = C (F s v) * X ^ d)
    (hk : trdeg ℂ A ≤ ((k + 1 : ℕ) : Cardinal)) :
    Nat.card (indices m F N) ≤ (N + 1) ^ k := by
  refine card_exponents_le (fun a ha ↦ coordinate_bound m F N ⟨a, ha⟩) ?_
  intro a ha n b hb hi
  let u : Fin (n + 1) → ι →₀ ℕ := Fin.cons a b
  have hu (j) : u j ∈ indices m F N := Fin.cases ha (fun i ↦ by simpa [u] using hb i) j
  choose s hs using (fun j ↦ (hu j).2)
  have ht := algebraicIndependent_of_initial (x := fun j ↦ x (s j)) hd φ
    (F := fun j ↦ F (s j)) (fun v j ↦ hφ v (s j)) hs
    (by simpa [u] using hi)
  have hle : ((n + 1 : ℕ) : Cardinal) ≤ trdeg ℂ A := by
    simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using
      ht.lift_cardinalMk_le_trdeg
  exact Nat.le_of_succ_le_succ (Nat.cast_le.mp (hle.trans hk))

end ComplexGeometry.Radial
