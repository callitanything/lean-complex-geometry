module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A compact perturbation preserves the degree of a proper map
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

theorem degree_compact_perturbation (o : HomologicalOrientation E E n) (hE : finrank ℝ E = n)
    {g : C(E, E)} (hg : IsProperMap g) (u : C(E, E)) (hs : HasCompactSupport u) :
    IsProperMap (g + u : C(E,E)) ∧ o.degree o hE g = o.degree o hE (g + u) := by
  let H : g.Homotopy (g + u) :=
    { toFun := fun tz ↦ g tz.2 + (tz.1.val : ℝ) • u tz.2
      continuous_toFun := by fun_prop
      map_zero_left := by simp
      map_one_left := by simp }
  have hp : IsProperMap H := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨H.continuous, ?_⟩
    intro K hK
    apply (isCompact_univ.prod ((hg.isCompact_preimage hK).union hs)).of_isClosed_subset
      (hK.isClosed.preimage H.continuous)
    rintro ⟨t,z⟩ hz
    refine ⟨mem_univ _, ?_⟩
    by_cases h : z ∈ tsupport u
    · exact Or.inr h
    · have hu := image_eq_zero_of_notMem_tsupport h
      change g z + (t.val : ℝ) • u z ∈ K at hz
      exact Or.inl (by simpa [hu] using hz)
  refine ⟨?_, o.degree_eq_of_homotopy o hE hE H hp⟩
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(g + u).continuous, ?_⟩
  intro K hK
  apply ((hg.isCompact_preimage hK).union hs).of_isClosed_subset
    (hK.isClosed.preimage (g + u).continuous)
  intro z hz
  by_cases h : z ∈ tsupport u
  · exact Or.inr h
  · have hu := image_eq_zero_of_notMem_tsupport h
    exact Or.inl (by simpa [hu] using hz)

theorem cut_linear {x : E} {r : ℝ} (hr : 0 < r) (c : ℂ) :
    ∃ u : C(E, E), HasCompactSupport u ∧
      EqOn u (fun z ↦ c • (z - x)) (closedBall x r) ∧ ∀ z, ‖u z‖ ≤ ‖c‖ * (2 * r) := by
  let := FiniteDimensional.proper ℂ E
  have hsub : closedBall x r ⊆ ball x (2 * r) := closedBall_subset_ball (by linarith)
  obtain ⟨a,ha,hb,hk,hI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall x r) isOpen_ball.isClosed_compl (disjoint_compl_right.mono_left hsub)
  refine ⟨⟨fun z ↦ a z • c • (z - x), by fun_prop⟩, ?_, ?_, ?_⟩
  · exact hk.smul_right
  · intro z hz
    change a z • c • (z - x) = _
    rw [show a z = 1 from ha hz, one_smul]
  · intro z
    change ‖a z • c • (z - x)‖ ≤ _
    by_cases hz : z ∈ ball x (2 * r)
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hI z).1]
      calc
        _ ≤ ‖c‖ * ‖z - x‖ := mul_le_of_le_one_left (by positivity) (hI z).2
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hz).le)
          (norm_nonneg _)
    · rw [show a z = 0 from hb hz, zero_smul, norm_zero]
      positivity

end ComplexGeometry.SurfaceIndex
