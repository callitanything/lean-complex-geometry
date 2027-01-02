module

public import ComplexGeometry.Surface.ProjectivePlane.Coordinates
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# Separation in the quotient topology of the projective plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Projectivization

theorem mk_eq_iff_cross (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (w : Fin 3 → ℂ) (hw : w ≠ 0) :
    mk ℂ v hv = mk ℂ w hw ↔ ∀ i j, v i * w j = v j * w i := by
  rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a,rfl⟩ i j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! hn
      exact hw (funext hn)
    refine ⟨v i / w i,funext fun j ↦ ?_⟩
    change v i / w i * w j = v j
    rw [div_mul_eq_mul_div,(div_eq_iff hi).mpr (h i j)]

theorem planeT2Space : T2Space ProjectivePlane := by
  let T := {v : Fin 3 → ℂ // v ≠ 0}
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk'
    (K := ℂ) (V := Fin 3 → ℂ))).mpr
  have he : {q : T × T | mk' ℂ q.1 = mk' ℂ q.2} =
      ⋂ i, ⋂ j, {q : T × T | q.1.val i * q.2.val j = q.1.val j * q.2.val i} := by
    ext q
    simp only [mem_ofPred_eq,mem_iInter]
    exact mk_eq_iff_cross _ q.1.property _ q.2.property
  rw [he]
  have hc (i : Fin 3) : Continuous (fun v : T ↦ v.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (((hc i).comp continuous_fst).mul ((hc j).comp continuous_snd))
      (((hc j).comp continuous_fst).mul ((hc i).comp continuous_snd))

attribute [scoped instance] planeT2Space

end ComplexGeometry.ProjectivePlane
