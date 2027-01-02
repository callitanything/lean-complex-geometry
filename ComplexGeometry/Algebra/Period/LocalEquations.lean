module

public import ComplexGeometry.Algebra.Period.Area
public import ComplexGeometry.Algebra.Period.Transverse
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import ComplexGeometry.Algebra.Period.AreaSign
import Mathlib.Tactic.Positivity.Finset

/-!
# Local linear equations of a family of relations
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {Q : I → I → ℚ}

/-- Locally the subspace is the kernel of a holomorphically varying
system of at most half as many equations as unknowns. The row index
and the equations may depend on the neighborhood. -/
def HasEquations (S : ℂ → Set (I → ℂ)) : Prop :=
  ∀ t : ℂ, ∃ (J : Type) (_ : Fintype J) (A : ℂ → (I → ℂ) →L[ℂ] (J → ℂ)),
    2 * Fintype.card J ≤ Fintype.card I ∧ DifferentiableAt ℂ A t ∧
    ∀ᶠ s in 𝓝 t, ∀ v, v ∈ S s ↔ A s v = 0

variable {S : ℂ → Set (I → ℂ)}

theorem HasEquations.nonneg_of_pos (hS : HasEquations S)
    (hn : ∀ t, ∀ v ∈ S t, v ≠ 0 → periodArea Q v ≠ 0) {t : ℂ}
    {v : I → ℂ} (hv : v ∈ S t) (hp : 0 < periodArea Q v) {w : I → ℂ} (hw : w ∈ S t) :
    0 ≤ periodArea Q w := by
  obtain ⟨J,_,A,_,_,h⟩ := hS t
  have he (u : I → ℂ) : u ∈ S t ↔ u ∈ LinearMap.ker (A t).toLinearMap :=
    h.self_of_nhds u
  exact periodArea_nonneg_of_pos (fun x hx ↦ hn t x ((he x).mpr hx))
    ((he v).mp hv) hp ((he w).mp hw)

omit [Fintype I] in
theorem eq_zero_of_conjugate {v : I → ℂ} (hv : (fun i ↦ conj (v i)) = 0) : v = 0 := by
  funext i
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp (congrFun hv i)

theorem HasEquations.exists_ne_zero [Nonempty I] (hS : HasEquations S) (t : ℂ) :
    ∃ v ∈ S t, v ≠ 0 := by
  obtain ⟨J,_,A,hd,_,h⟩ := hS t
  by_contra! hn
  have hi : Injective (A t).toLinearMap :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ hn v ((h.self_of_nhds v).mpr hv)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  simp only [finrank_pi] at he
  have := Fintype.card_pos (α := I)
  omega

/-- A positive kernel has trivial intersection with the conjugate of
another positive kernel. -/
theorem isInvertible_of_nonneg {J K : Type} [Fintype J] [Fintype K]
    {A : (I → ℂ) →L[ℂ] (J → ℂ)} {P : (I → ℂ) →L[ℂ] (K → ℂ)}
    (hd : Fintype.card J + Fintype.card K ≤ Fintype.card I)
    (hn : ∀ v, A v = 0 → v ≠ 0 → periodArea Q v ≠ 0)
    (ha : ∀ v, A v = 0 → 0 ≤ periodArea Q v)
    (hp : ∀ v, P v = 0 → 0 ≤ periodArea Q v) :
    (A.prod (conjugate P)).IsInvertible := by
  apply isInvertible_prod hd
  intro v hv hq
  by_contra h
  have he := hp _ ((conjugate_kernel P v).mp hq)
  rw [periodArea_conj] at he
  exact hn v hv h (le_antisymm (neg_nonneg.mp he) (ha v hv))

end ComplexGeometry.PeriodKernel
