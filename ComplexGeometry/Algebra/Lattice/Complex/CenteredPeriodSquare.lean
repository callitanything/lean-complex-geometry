module

public import ComplexGeometry.Algebra.Lattice.Complex.LatticePeriodPair

/-!
# Recognizing the whole lattice in a centered square
-/

@[expose] public noncomputable section

open Function Filter Set Metric Module
open scoped Topology

namespace ComplexGeometry



theorem periodMap_int (u v : ℂ) (m n : ℤ) :
    periodMap u v ((m : ℝ),(n : ℝ)) = m * u + n * v := by
  simp [periodMap_apply,Complex.real_smul]

private theorem eq_zero_of_cast_small {m : ℤ} (hm : |(m : ℝ)| ≤ 1 / 2) : m = 0 := by
  by_contra hn
  have h : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  linarith

theorem period_eq_zero_of_small_coordinates {P : PeriodPair} {z : ℝ × ℝ}
    (hz : z ∈ closedBall (0 : ℝ × ℝ) (1 / 2))
    (h : periodMap P.ω₁ P.ω₂ z ∈ P.lattice) : periodMap P.ω₁ P.ω₂ z = 0 := by
  obtain ⟨m,n,h⟩ := PeriodPair.mem_lattice.mp h
  rw [← periodMap_int] at h
  have he := injective_periodMap P.indep h
  subst z
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hz
  rw [eq_zero_of_cast_small hz.1,eq_zero_of_cast_small hz.2]
  simp [periodMap_apply]

theorem exists_small_period_remainder (P : PeriodPair) (t : ℂ) :
    ∃ z ∈ closedBall (0 : ℝ × ℝ) (1 / 2), t - periodMap P.ω₁ P.ω₂ z ∈ P.lattice := by
  obtain ⟨⟨a,b⟩,rfl⟩ := surjective_periodMap P.indep t
  let w : ℝ × ℝ := (round a,round b)
  refine ⟨(a,b) - w,?_,?_⟩
  · simp only [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,w,
      Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_sub_round _,abs_sub_round _⟩
  · rw [map_sub,sub_sub_cancel]
    exact PeriodPair.mem_lattice.mpr ⟨round a,round b,(periodMap_int _ _ _ _).symm⟩

theorem eq_lattice_of_small_periods (P : PeriodPair) {L : Submodule ℤ ℂ}
    (hu : P.ω₁ ∈ L) (hv : P.ω₂ ∈ L)
    (h : ∀ z ∈ closedBall (0 : ℝ × ℝ) (1 / 2),
      periodMap P.ω₁ P.ω₂ z ∈ L → periodMap P.ω₁ P.ω₂ z = 0) :
    L = P.lattice := by
  have hle : P.lattice ≤ L := Submodule.span_le.mpr (show
    ({P.ω₁,P.ω₂} : Set ℂ) ⊆ L from insert_subset hu (singleton_subset_iff.mpr hv))
  refine le_antisymm ?_ hle
  intro t ht
  obtain ⟨z,hz,h'⟩ := exists_small_period_remainder P t
  have hm := sub_mem ht (hle h')
  rw [sub_sub_cancel] at hm
  rwa [h z hz hm,sub_zero] at h'

end ComplexGeometry
