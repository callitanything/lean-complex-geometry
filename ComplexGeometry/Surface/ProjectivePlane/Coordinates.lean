module

public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# Projective plane coordinates on the quotient of nonzero triples
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Projectivization

/-- The complex projective plane with the quotient topology. -/
abbrev ProjectivePlane := Projectivization ℂ (Fin 3 → ℂ)

namespace ProjectivePlane

theorem coordinate_cases (i j : Fin 3) :
    j = i ∨ j = i.succAbove 0 ∨ j = i.succAbove 1 := by
  revert i j
  decide

theorem other_indices_ne (i : Fin 3) : i.succAbove 0 ≠ i.succAbove 1 := by
  revert i
  decide

/-- The two affine coordinates obtained by deleting the pivot. -/
def ratios (i : Fin 3) (v : Fin 3 → ℂ) : ℂ × ℂ :=
  (v (i.succAbove 0) / v i,v (i.succAbove 1) / v i)

/-- The representative with pivot one. -/
def normalized (i : Fin 3) (z : ℂ × ℂ) (j : Fin 3) : ℂ :=
  if j = i then 1 else if j = i.succAbove 0 then z.1 else z.2

@[simp] theorem normalized_self (i : Fin 3) (z : ℂ × ℂ) :
    normalized i z i = 1 := by simp [normalized]

theorem normalized_ne_zero (i : Fin 3) (z : ℂ × ℂ) : normalized i z ≠ 0 := by
  intro he
  exact one_ne_zero (show (1 : ℂ) = 0 from (normalized_self i z).symm.trans (congrFun he i))

@[simp] theorem ratios_normalized (i : Fin 3) (z : ℂ × ℂ) :
    ratios i (normalized i z) = z := by
  simp [ratios,normalized,Fin.succAbove_ne,(other_indices_ne i).symm]

theorem normalized_ratios (i : Fin 3) (v : Fin 3 → ℂ) (h : v i ≠ 0) :
    v i • normalized i (ratios i v) = v := by
  funext j
  rcases coordinate_cases i j with hj|hj|hj <;> subst j <;>
    simp [ratios,normalized,Fin.succAbove_ne,(other_indices_ne i).symm,mul_div_cancel₀ _ h]

/-- The chart domain, expressed on any representative. -/
def patch (i : Fin 3) : Set ProjectivePlane := {p | p.rep i ≠ 0}

theorem mem_patch_mk (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mk ℂ v hv ∈ patch i ↔ v i ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  change (mk ℂ v hv).rep i ≠ 0 ↔ _
  rw [← ha]
  change (a : ℂ) * v i ≠ 0 ↔ _
  simp [a.ne_zero]

theorem ratios_rep_mk (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    ratios i (mk ℂ v hv).rep = ratios i v := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  change ratios i ((a : ℂ) • v) = _
  simp only [ratios,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ a.ne_zero]

theorem exists_mem_patch (p : ProjectivePlane) : ∃ i, p ∈ patch i := by
  by_contra! hn
  exact p.rep_ne_zero (funext fun i ↦ not_not.mp (hn i))

end ProjectivePlane

end ComplexGeometry
