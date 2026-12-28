module

public import ComplexGeometry.Analysis.Cousin.GrowthTransform
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Partitions on the affine chart of a projective line

Use a finite open cover with a single patch at infinity. Within a fixed
disc the derivatives of the partition have a single bound.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti Metric MeasureTheory
open scoped Topology ComplexConjugate ContDiff
open scoped Manifold

namespace ComplexGeometry.ProjectiveGrowth

variable {ι : Type*}

/-- An open cover of the plane with all overlaps in a fixed disc. -/
structure Cover (ι : Type*) where
  U : ι → Set ℂ
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ z, ∃ i, z ∈ U i
  radius : ℝ
  one_le : 1 ≤ radius
  outer : ∀ {i j z}, z ∈ U i → z ∈ U j → radius < ‖z‖ → i = j

namespace Cover

variable (A : Cover ι)

def index (z : ℂ) : ι := (A.cover z).choose

theorem mem (z : ℂ) : z ∈ A.U (A.index z) := (A.cover z).choose_spec

variable [Fintype ι]

theorem exists_partition :
    ∃ χ : ι → ℂ → ℂ, (∀ j, ContDiff ℝ ∞ (χ j)) ∧
      (∀ j, tsupport (χ j) ⊆ A.U j) ∧ (∀ z, ∑ j, χ j z = 1) ∧
      ∀ j z, ‖χ j z‖ ≤ 1 := by
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    isClosed_univ A.U A.isOpen (fun z _ ↦ mem_iUnion.mpr (A.cover z))
  refine ⟨fun j z ↦ ↑(ρ j z), ?_, ?_, ?_, ?_⟩
  · intro j
    have h : ContDiff ℝ ∞ (ρ j) := contMDiff_iff_contDiff.mp (ρ j).contMDiff
    exact Complex.ofRealCLM.contDiff.comp h
  · intro j
    refine Subset.trans (closure_mono ?_) (hρ j)
    intro z hz
    exact fun h ↦ hz (by change (ρ j z : ℂ) = 0; rw [show ρ j z = 0 from h]; simp)
  · intro z
    rw [← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ _)]
    rfl
  · intro j z
    rw [Complex.norm_of_nonneg (ρ.nonneg j z)]
    exact ρ.le_one j z

def cutoff (j : ι) : ℂ → ℂ := A.exists_partition.choose j

theorem smooth (j : ι) : ContDiff ℝ ∞ (A.cutoff j) := A.exists_partition.choose_spec.1 j

theorem subordinate (j : ι) : tsupport (A.cutoff j) ⊆ A.U j :=
  A.exists_partition.choose_spec.2.1 j

theorem sum_eq_one (z : ℂ) : ∑ j, A.cutoff j z = 1 :=
  A.exists_partition.choose_spec.2.2.1 z

theorem norm_le (j : ι) (z : ℂ) : ‖A.cutoff j z‖ ≤ 1 :=
  A.exists_partition.choose_spec.2.2.2 j z

theorem locally_zero {j : ι} {z : ℂ} (h : z ∉ A.U j) :
    A.cutoff j =ᶠ[𝓝 z] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun hz ↦ h (A.subordinate j hz))

theorem exists_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j z, ‖z‖ ≤ A.radius →
      ‖conjWirtingerDeriv (A.cutoff j) z 1‖ ≤ B := by
  choose C hC using fun j ↦ (isCompact_closedBall (0 : ℂ) A.radius).exists_bound_of_continuousOn
    (((A.smooth j).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_conjWirtingerDeriv_apply
      1).continuousOn
  obtain ⟨D,hD⟩ := (finite_range C).bddAbove
  exact ⟨max D 0,le_max_right _ _,fun j z hz ↦
    (hC j z (by simpa using hz)).trans ((hD (mem_range_self j)).trans (le_max_left _ _))⟩

end Cover

end ComplexGeometry.ProjectiveGrowth
