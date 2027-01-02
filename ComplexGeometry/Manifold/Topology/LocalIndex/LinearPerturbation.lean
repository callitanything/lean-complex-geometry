module

import ComplexGeometry.Manifold.Topology.LocalIndex.CompactPerturbation
import ComplexGeometry.Manifold.Topology.LocalIndex.RegularDegree
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-!
# A linear perturbation removes a critical point without changing degree
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

theorem small_invertible_shift (A : E →L[ℂ] E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℂ, ‖c‖ < δ ∧ Bijective (A + c • ContinuousLinearMap.id ℂ E) := by
  let D : Module.End ℂ E := A.toLinearMap
  have h := Module.End.finite_hasEigenvalue D
  obtain ⟨w, hw, hn⟩ := (Ioo_infinite hδ).exists_notMem_finite
    (h.preimage (f := fun u : ℝ ↦ -(u : ℂ)) (by
      intro a _ b _ he
      simpa using he))
  refine ⟨w, by simpa [Real.norm_of_nonneg hw.1.le] using hw.2, ?_⟩
  let B := A + (w : ℂ) • ContinuousLinearMap.id ℂ E
  have hB : Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro v hv
    by_contra hv'
    apply hn
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv'⟩
    rw [neg_smul, eq_neg_iff_add_eq_zero]
    exact hv
  exact ⟨hB, (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hB⟩

theorem degree_pos_of_isolated (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    {g : C(E,E)} (hg : IsProperMap g) {x : E} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (ha : ∀ z ∈ ball x r, AnalyticAt ℂ g z)
    (hb : ∀ z, r ≤ dist z x → δ ≤ ‖g z - g x‖) :
    0 < o.degree o hE g := by
  have hr' : 0 < 2 * r := by positivity
  obtain ⟨c,hc,hD⟩ := small_invertible_shift (fderiv ℂ g x)
    (div_pos (half_pos hδ) hr')
  have hc' := (lt_div_iff₀ hr').mp hc
  obtain ⟨u, hk, he, hle⟩ := cut_linear (x := x) hr c
  obtain ⟨hf, heq⟩ := degree_compact_perturbation o hE hg u hk
  have hu : ∀ z ∈ ball x r, (⇑u) =ᶠ[𝓝 z] fun w ↦ c • (w - x) :=
    fun _ hz ↦ eventually_of_mem (isOpen_ball.mem_nhds hz)
      fun _ hw ↦ he (ball_subset_closedBall hw)
  have hm := mem_ball_self hr (x := x)
  have hreg (z) (hz : z ∈ ball x r) : AnalyticAt ℂ (g + u : C(E,E)) z :=
    (ha z hz).add ((analyticAt_const.smul (analyticAt_id.sub analyticAt_const)).congr (hu z hz).symm)
  have hdu : HasFDerivAt u (c • ContinuousLinearMap.id ℂ E) x :=
    (((hasFDerivAt_id x).sub_const x).const_smul c).congr_of_eventuallyEq (hu x hm)
  have hd : HasFDerivAt (g + u : C(E,E))
      (fderiv ℂ g x + c • ContinuousLinearMap.id ℂ E) x :=
    (ha x hm).differentiableAt.hasFDerivAt.add hdu
  rw [heq]
  apply degree_pos_near o hE hf (hreg x hm) (by rwa [hd.fderiv]) (half_pos hδ)
  intro z hz
  apply hreg
  rw [mem_ball]
  by_contra! hz'
  have hux : u x = 0 := by rw [(hu x hm).eq_of_nhds]; simp
  have hbound : ‖g z - g x‖ ≤ ‖(g + u : C(E,E)) z - (g + u : C(E,E)) x‖ + ‖u z‖ := by
    simpa [hux, sub_right_comm, add_sub_right_comm] using
      norm_sub_le ((g z + u z) - g x) (u z)
  linarith [hb z hz', hle z]

end ComplexGeometry.SurfaceIndex
