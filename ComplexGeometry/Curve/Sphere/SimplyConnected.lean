module

public import ComplexGeometry.Curve.Sphere.Charts
import ComplexGeometry.Topology.Homotopy.SimplyConnectedUnion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Simple connectivity of the Riemann sphere by its two affine charts
-/

public section

open Set

namespace ComplexGeometry.RiemannSphere

theorem isPathConnected_overlap : IsPathConnected (affine.source ∩ atInfinity.source) := by
  have he : affine.source ∩ atInfinity.source =
      (fun z : ℂ ↦ (↑z : RiemannSphere)) '' ({0}ᶜ : Set ℂ) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [affine]
    | coe z => simp [affine]
  rw [he]
  exact (isPathConnected_compl_singleton_of_one_lt_rank (by
    rw [Complex.rank_real_complex]
    norm_num) (0 : ℂ)).image OnePoint.continuous_coe

theorem simplyConnected : SimplyConnectedSpace RiemannSphere := by
  have hs (e : OpenPartialHomeomorph RiemannSphere ℂ) (h : e.target = univ) :
      IsSimplyConnected e.source := by
    have ht : ContractibleSpace e.target := by
      rw [h]
      exact (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
    let := e.toHomeomorphSourceTarget.contractibleSpace_iff.mpr ht
    exact SimplyConnectedSpace.ofContractible _
  apply simplyConnectedSpace_of_open_pair affine.open_source atInfinity.open_source
    (hs affine rfl) (hs atInfinity atInfinity_target) isPathConnected_overlap
  apply eq_univ_of_forall
  intro x
  induction x using OnePoint.rec with
  | infty => simp
  | coe z => simp [affine]

end ComplexGeometry.RiemannSphere
