module

public import ComplexGeometry.Manifold.Topology.LocalIndex.LinearPerturbation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.ProperExtension
public import TauCeti.Analysis.Complex.IsolatedZero

/-!
# Positive local index at an isolated holomorphic zero

The proof uses a compactly supported linear perturbation, followed by
a regular value calculation in the unperturbed coordinate ball. See
also TauCeti, AlgebraicTopology/Singular/LocalHomology/Holomorphic.lean,
for the local degree of a holomorphic map.
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

theorem localIndex_pos (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    {x : E} {f : C(E,E)} (ha : AnalyticAt ℂ f x) (hi : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x) :
    0 < o.localIndex o f x := by
  let := FiniteDimensional.proper ℂ E
  rw [eventually_nhdsWithin_iff] at hi
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.eventually_iff.mp (ha.eventually_analyticAt.and hi)
  have he : ∀ z ∈ closedBall x r, f z = f x → z = x :=
    fun z hz hzx ↦ of_not_not fun hn ↦ (h hz).2 hn hzx
  obtain ⟨δ, hδ, hmin⟩ := exists_pos_le_norm_of_mem_sphere (a := x) (ρ := r)
    (f := fun z ↦ f z - f x) (f.continuous.continuousOn.sub continuousOn_const)
    (fun z hz ↦ sub_ne_zero.mpr fun hz' ↦ ne_of_mem_sphere hz hr.ne'
      (he z (sphere_subset_closedBall hz) hz'))
  obtain ⟨g, hg, hg', hout, -, hind⟩ := o.exists_isProperMap_eqOn_localIndex_eq_degree o
    hE hE hr.le hδ hmin (fun z hz ↦ he z (ball_subset_closedBall hz))
  rw [hind]
  apply degree_pos_of_isolated o hE hg hr hδ
  · intro z hz
    exact (h (ball_subset_closedBall hz)).1.congr
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hg' (ball_subset_closedBall hw)).symm)
  · rw [hg' (mem_closedBall_self hr.le)]
    exact hout

end ComplexGeometry.SurfaceIndex
