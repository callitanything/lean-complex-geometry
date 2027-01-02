module

import ComplexGeometry.Algebra.Polynomial.TranscendenceSpecialization
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# A finite set of possible residues along a zero locus
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Algebra Polynomial

variable {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
  {s t : A}

/-- A single finite set works for every specialization where both elements
lift to a regular algebra and the first specializes to zero. Only the two
lifts are needed, even when the ambient algebra is a field. -/
theorem finite_specializations_of_trdeg_le_one (h : trdeg K A ≤ 1) (hs : s ≠ 0) (t : A) :
    ∃ Z : Set K, Z.Finite ∧
      ∀ {B L : Type*} [CommRing B] [CommRing L] [Algebra K B] [Algebra K L]
        (φ : A →ₐ[K] L) (j : B →ₐ[K] L) (_ : Injective j)
        (ev : B →ₐ[K] K) {a b : B},
        j a = φ s → j b = φ t → ev a = 0 → ev b ∈ Z := by
  obtain ⟨p, hp, u, hu, he⟩ := exists_polynomial_multiple_of_trdeg_le_one h hs t
  refine ⟨_, p.roots.finite_toSet, ?_⟩
  intro B L _ _ _ _ φ j hj ev a b ha hb ha0
  have hsub : adjoin K ({s, t} : Set A) ≤ j.range.comap φ := by
    apply adjoin_le
    rintro y (rfl | hty)
    · exact ⟨a, ha⟩
    · obtain rfl := Set.mem_singleton_iff.mp hty
      exact ⟨b, hb⟩
  obtain ⟨v, hv⟩ := (show φ u ∈ j.range from hsub hu)
  change j v = φ u at hv
  have he' : a * v = aeval b p := by
    apply hj
    rw [map_mul, ha, hv, ← map_mul, he, ← aeval_algHom_apply, ← aeval_algHom_apply, hb]
  apply (mem_roots hp).mpr
  change aeval (ev b) p = 0
  rw [aeval_algHom_apply, ← he', map_mul, ha0, zero_mul]

end ComplexGeometry
