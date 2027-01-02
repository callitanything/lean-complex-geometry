module

public import ComplexGeometry.Surface.ProjectivePlane.Patch
public import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# The three normalized affine charts of the complex projective plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Projectivization

/-- Delete the pivot and divide the two remaining coordinates by it. -/
def affine (i : Fin 3) : OpenPartialHomeomorph ProjectivePlane (ℂ × ℂ) where
  toFun p := ratios i p.rep
  invFun z := mk ℂ (normalized i z) (normalized_ne_zero i z)
  source := patch i
  target := univ
  map_source' _ _ := trivial
  map_target' z _ := (mem_patch_mk i _ _).mpr (by simp)
  left_inv' p hp := by
    change mk ℂ (normalized i (ratios i p.rep)) _ = p
    exact ((mk_eq_mk_iff' ℂ _ _ p.rep_ne_zero _).mpr
      ⟨_,normalized_ratios i p.rep hp⟩).symm.trans p.mk_rep
  right_inv' z _ := (ratios_rep_mk i _ _).trans (ratios_normalized i z)
  open_source := isOpen_patch i
  open_target := isOpen_univ
  continuousOn_toFun _ hp := (continuousAt_ratios_rep i hp).continuousWithinAt
  continuousOn_invFun := (continuous_mk (continuous_normalized i) (normalized_ne_zero i)).continuousOn

theorem mem_affine_source (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    mk ℂ v hv ∈ (affine i).source ↔ v i ≠ 0 :=
  mem_patch_mk i v hv

theorem affine_mk (i : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    affine i (mk ℂ v hv) = ratios i v :=
  ratios_rep_mk i v hv

@[simp] theorem affine_target (i : Fin 3) : (affine i).target = univ := rfl

theorem affine_symm (i : Fin 3) (z : ℂ × ℂ) :
    (affine i).symm z = mk ℂ (normalized i z) (normalized_ne_zero i z) := rfl

/-- The atlas uses the existing quotient topology. -/
@[instance_reducible] def planeCharts : ChartedSpace (ℂ × ℂ) ProjectivePlane where
  atlas := range affine
  chartAt p := affine (exists_mem_patch p).choose
  mem_chart_source p := (exists_mem_patch p).choose_spec
  chart_mem_atlas _ := mem_range_self _

attribute [scoped instance] planeCharts

theorem affine_mem_atlas (i : Fin 3) :
    affine i ∈ atlas (ℂ × ℂ) ProjectivePlane := mem_range_self _

end ComplexGeometry.ProjectivePlane
