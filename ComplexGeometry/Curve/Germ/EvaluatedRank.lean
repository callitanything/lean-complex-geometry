module

import ComplexGeometry.Algebra.LinearMap.Minors
import ComplexGeometry.Curve.Germ.CurveDivisibility
import ComplexGeometry.Curve.Germ.MatrixRank
public import ComplexGeometry.Manifold.Germ.ScalarGerm
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import ComplexGeometry.Algebra.LinearMap.PrincipalMinors
import ComplexGeometry.Curve.Germ.Principal
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# The rank of a matrix of germs after evaluation at nearby points

A minor that is nonzero as a germ has a nonzero value at every point of
a punctured neighborhood. At the center itself the rank may drop.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

namespace holomorphicGerms

variable {U : Opens B} {x : B}

theorem eventually_value_ne_zero_of_ofOpen_ne_zero (hx : x ∈ U) (f : HolomorphicFunction ℂ U)
    (hf : ofOpen ℂ hx f ≠ 0) :
    ∀ᶠ y in 𝓝[≠] x, ∀ hy : y ∈ U, f ⟨y,hy⟩ ≠ 0 := by
  have hc := contMDiffAt_extend f hx
  have ht : curveOrderAt (extend f) x ≠ ⊤ := fun h ↦
    hf ((ofFun_eq_zero_iff hc).mpr (curveOrderAt_eq_top.mp h))
  filter_upwards [eventually_ne_zero_of_curveOrderAt_ne_top hc ht] with y hy hyU
  rwa [extend_apply f hyU] at hy

variable {I J : Type*} [Finite I] [Finite J] (A : Matrix I J (HolomorphicFunction ℂ U))

theorem eventually_rank_ofOpen_le_rank_value (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[≠] x, ∀ hy : y ∈ U,
      (A.map (ofOpen ℂ hy)).rank ≤ (A.map fun f ↦ f ⟨y,hy⟩).rank := by
  let := isPrincipalIdealRing_curve x
  obtain ⟨r,c,hn⟩ := (le_rank_iff_exists_nonzero_minor_of_pid (A.map (ofOpen ℂ hx))).mp le_rfl
  have hd : ofOpen ℂ hx (A.submatrix r c).det ≠ 0 := by
    rwa [RingHom.map_det]
  filter_upwards [eventually_value_ne_zero_of_ofOpen_ne_zero hx _ hd,
    (eventually_rank_ofOpen_eq A hx).filter_mono nhdsWithin_le_nhds] with y hy he hyU
  rw [he hyU, le_rank_iff_exists_nonzero_minor]
  refine ⟨r,c,?_⟩
  have hv := hy hyU
  rw [← value_ofOpen hyU, RingHom.map_det] at hv
  change (value : holomorphicGerms ℂ y →ₐ[ℂ] ℂ).toRingHom _ ≠ 0 at hv
  rw [RingHom.map_det] at hv
  convert hv using 2
  ext i j
  exact (value_ofOpen hyU _).symm

end holomorphicGerms

end ComplexGeometry
