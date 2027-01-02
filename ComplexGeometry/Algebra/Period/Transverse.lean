module

public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A complementary system of equations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {Q : I → I → ℚ}
variable {J K : Type} [Fintype J] [Fintype K]

/-- The map obtained by conjugating in both source and target. -/
def conjugate (A : (I → ℂ) →L[ℂ] (J → ℂ)) : (I → ℂ) →L[ℂ] (J → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v j ↦ conj (A (fun i ↦ conj (v i)) j)
      map_add' := by
        intro v w
        have he : (fun i ↦ conj ((v + w) i)) = (fun i ↦ conj (v i)) + (fun i ↦ conj (w i)) := by
          ext i : 1
          simp
        simp only [he,map_add]
        ext j : 1
        simp
      map_smul' := by
        intro c v
        have he : (fun i ↦ conj ((c • v) i)) = conj c • (fun i ↦ conj (v i)) := by
          ext i : 1
          simp
        simp only [he,map_smul]
        ext j : 1
        simp }

omit [Fintype J] in
theorem conjugate_apply (A : (I → ℂ) →L[ℂ] (J → ℂ)) (v : I → ℂ) (j : J) :
    conjugate A v j = conj (A (fun i ↦ conj (v i)) j) := rfl

omit [Fintype J] in
theorem conjugate_kernel (A : (I → ℂ) →L[ℂ] (J → ℂ)) (v : I → ℂ) :
    conjugate A v = 0 ↔ A (fun i ↦ conj (v i)) = 0 := by
  simp only [funext_iff,conjugate_apply, Pi.zero_apply,map_eq_zero]

theorem isInvertible_prod {A : (I → ℂ) →L[ℂ] (J → ℂ)} {P : (I → ℂ) →L[ℂ] (K → ℂ)}
    (hd : Fintype.card J + Fintype.card K ≤ Fintype.card I)
    (h : ∀ v, A v = 0 → P v = 0 → v = 0) : (A.prod P).IsInvertible := by
  let L := (A.prod P).toLinearMap
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    exact fun v hv ↦ h v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have he : finrank ℂ (I → ℂ) = finrank ℂ ((J → ℂ) × (K → ℂ)) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    simpa only [finrank_prod,finrank_pi] using hd
  have hs : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  exact ⟨(LinearEquiv.ofBijective L ⟨hi,hs⟩).toContinuousLinearEquiv, rfl⟩

end ComplexGeometry.PeriodKernel
