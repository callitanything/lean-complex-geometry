module

import ComplexGeometry.LineBundle.Exponential.Range
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Exponential.Class
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Logarithms of powers of a non-torsion class with torsion Chern class
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.LineClass

namespace ComplexGeometry.LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  {ι : Type*} (L : LineCocycle E M ι)

open PicardGroup

/-- A topologically trivial positive power of a line of infinite order
gives a nonzero class in first structure cohomology. -/
theorem exists_ne_zero_exponential_of_nsmul_firstChern
    (hL : ¬ IsOfFinOrder L.picardClass) {n : ℕ} (hn : 0 < n) (h : n • L.firstChern = 0) :
    ∃ β : holomorphicCohomology E M 1, β ≠ 0 ∧ exponentialClass β = L.picardClass ^ n := by
  have hc : chernClass (L.picardClass ^ n) = 0 := by
    rw [← zpow_natCast,← L.picardClass_power,chernClass_picardClass,firstChern_power,
      natCast_zsmul,h]
  obtain ⟨β,hβ⟩ := (mem_range_exponentialClass_iff _).mpr hc
  refine ⟨β,?_,hβ⟩
  rintro rfl
  rw [exponentialClass_zero] at hβ
  exact hL (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hβ.symm⟩)

end ComplexGeometry.LineCocycle
