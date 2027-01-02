module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Holomorphic dependence of solutions with fixed projection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Topology

namespace ComplexGeometry.PeriodKernel

open Module
open scoped ComplexConjugate

variable {I : Type} [Fintype I] {Q : I → I → ℚ}
variable {J K : Type} [Fintype J] [Fintype K]

variable {A : ℂ → (I → ℂ) →L[ℂ] (J → ℂ)} {P : (I → ℂ) →L[ℂ] (K → ℂ)} {t : ℂ}

theorem differentiableAt_prod (h : DifferentiableAt ℂ A t)
    (P : (I → ℂ) →L[ℂ] (K → ℂ)) :
    DifferentiableAt ℂ (fun s ↦ (A s).prod P) t :=
  (ContinuousLinearMap.prodₗᵢ (𝕜 := ℂ) (E := I → ℂ) (F := J → ℂ) (G := K → ℂ)
    ℂ).toContinuousLinearEquiv.differentiableAt.comp t (h.prodMk (differentiableAt_const P))

theorem eventually_isInvertible_prod (h : DifferentiableAt ℂ A t)
    (ht : ((A t).prod P).IsInvertible) :
    ∀ᶠ s in 𝓝 t, ((A s).prod P).IsInvertible :=
  (differentiableAt_prod h P).continuousAt.eventually ht.eventually_nhds

theorem differentiableAt_prod_inverse (h : DifferentiableAt ℂ A t)
    (ht : ((A t).prod P).IsInvertible) (y : K → ℂ) :
    DifferentiableAt ℂ (fun s ↦ ((A s).prod P).inverse (0,y)) t := by
  have hi : DifferentiableAt ℂ (fun s ↦ ((A s).prod P).inverse) t :=
    DifferentiableAt.comp (g := fun T : (I → ℂ) →L[ℂ] (J → ℂ) × (K → ℂ) ↦ T.inverse) t
      ((ht.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero)
      (differentiableAt_prod h P)
  exact hi.clm_apply (differentiableAt_const (0,y))

omit [Fintype I] [Fintype J] [Fintype K] in
theorem prod_inverse_eq {M : (I → ℂ) →L[ℂ] (J → ℂ)}
    (hm : (M.prod P).IsInvertible) {v : I → ℂ} {y : K → ℂ} :
    (M.prod P).inverse (0,y) = v ↔ M v = 0 ∧ P v = y := by
  rw [hm.inverse_apply_eq]
  simp [Prod.ext_iff,eq_comm]

end ComplexGeometry.PeriodKernel
