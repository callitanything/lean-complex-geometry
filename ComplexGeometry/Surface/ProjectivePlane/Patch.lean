module

public import ComplexGeometry.Surface.ProjectivePlane.Coordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Continuity of the normalized affine coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Projectivization

theorem isOpen_patch (i : Fin 3) : IsOpen (patch i) := by
  let T := {v : Fin 3 → ℂ // v ≠ 0}
  rw [← (isQuotientMap_mk' (K := ℂ)).isOpen_preimage]
  have he : (mk' ℂ) ⁻¹' patch i = {v : T | v.val i ≠ 0} := by
    ext v
    exact mem_patch_mk i v.val v.property
  rw [he]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtypeVal) continuous_const

theorem continuousAt_ratios_rep (i : Fin 3) {p : ProjectivePlane} (hp : p ∈ patch i) :
    ContinuousAt (fun q : ProjectivePlane ↦ ratios i q.rep) p := by
  induction p using Projectivization.ind with
  | h v hv =>
    have hi := (mem_patch_mk i v hv).mp hp
    let T := {v : Fin 3 → ℂ // v ≠ 0}
    let w : T := ⟨v,hv⟩
    let f := fun q : ProjectivePlane ↦ ratios i q.rep
    change ContinuousAt f (mk' ℂ w)
    rw [← isOpenQuotientMap_mk'.continuousAt_comp_iff]
    have he : f ∘ mk' ℂ = fun u : T ↦ ratios i u.val := by
      funext u
      exact ratios_rep_mk i u.val u.property
    rw [he]
    have hc (j : Fin 3) : ContinuousAt (fun u : T ↦ u.val j) w :=
      ((continuous_apply j).comp continuous_subtypeVal).continuousAt
    exact ((hc _).div (hc i) hi).prodMk ((hc _).div (hc i) hi)

theorem contDiff_normalized_apply (i j : Fin 3) :
    ContDiff ℂ ∞ (fun z ↦ normalized i z j) := by
  unfold normalized
  split_ifs <;> fun_prop

theorem continuous_normalized (i : Fin 3) : Continuous (normalized i) :=
  continuous_pi fun j ↦ (contDiff_normalized_apply i j).continuous

end ComplexGeometry.ProjectivePlane
