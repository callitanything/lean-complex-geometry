module

import ComplexGeometry.Algebra.Period.BoundedColumns
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.Real.Lemmas
public import ComplexGeometry.Algebra.Period.RationalAction
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# Finiteness of integral matrices stabilizing period relations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}
  {A : (I → ℂ) →L[ℂ] (J → ℂ)}
  (hn : ∀ v, A v = 0 → v ≠ 0 → periodArea Q v ≠ 0)
  (hd : 2 * Fintype.card J ≤ Fintype.card I)

theorem finite_integral_entries (c : ℝ) :
    {q : ℚ | (∃ a : ℤ, q = (a : ℚ)) ∧ ‖(q : ℂ)‖ ≤ c}.Finite := by
  have h : {a : ℤ | (a : ℝ) ∈ Icc (-c) c}.Finite :=
    (Int.isClosedEmbedding_coe_real.isCompact_preimage isCompact_Icc).finite_of_discrete
  apply (h.image (fun a : ℤ ↦ (a : ℚ))).subset
  rintro _ ⟨⟨a,rfl⟩,ha⟩
  refine ⟨a,abs_le.mp ?_,rfl⟩
  simpa only [Rat.cast_intCast, ← Complex.ofReal_intCast, Complex.norm_real,
    Real.norm_eq_abs] using ha

include hn hd in
theorem finite_integral_stabilizer :
    {M : I → I → ℚ | (∀ i j, ∃ a : ℤ, M i j = (a : ℚ)) ∧
      (∀ z, A z = 0 → A (transform M z) = 0) ∧
      (∀ z, |periodArea Q (transform M z)| = |periodArea Q z|)}.Finite := by
  choose C hC using exists_bound_on_column hn hd
  let S (j : I) := {q : ℚ | (∃ a : ℤ, q = (a : ℚ)) ∧ ‖(q : ℂ)‖ ≤ C j}
  have h : {v : I → ℚ | ∀ j, v j ∈ S j}.Finite :=
    Set.Finite.pi' fun j ↦ finite_integral_entries (C j)
  have h' : {M : I → I → ℚ | ∀ i j, M i j ∈ S j}.Finite :=
    Set.Finite.pi' fun _ ↦ h
  exact h'.subset fun M hm i j ↦ ⟨hm.1 i j, hC j M hm.2.1 hm.2.2 i⟩

end ComplexGeometry.PeriodKernel
