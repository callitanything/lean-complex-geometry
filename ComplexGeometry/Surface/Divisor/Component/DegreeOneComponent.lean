module

public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisorDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# The unique positive component of a line of degree one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {S T : Set X}
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {a : K.sections} {b : K.Hom L} {x : X}

namespace LineCocycle

namespace IsCompactDivisor

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (D : IsCompactDivisor s) (C : ↥(divisorComponents s))
  [T2Space X] (d : finrank ℂ E = 2)
  {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  (H : IsDivisorLine s A) {u : moduleCohomology A 0}

theorem lineDegree_eq_sum [Fintype ↥(divisorComponents s)] :
    D.lineDegree d H =
      ∑ j : ↥(divisorComponents s), (D.weight j : ℤ) * D.multidegree d H j :=
  finsum_eq_sum_of_fintype _

/-- A nonnegative multidegree of total degree one singles out a unique
component. The original divisor has multiplicity one there. -/
theorem exists_unique_degree_one_component (hn : ∀ j, 0 ≤ D.multidegree d H j)
    (hd : D.lineDegree d H = 1) :
    ∃! j, D.weight j = 1 ∧ D.multidegree d H j = 1 ∧
      ∀ k, k ≠ j → D.multidegree d H k = 0 := by
  classical
  let := D.finite.fintype
  let f := fun j ↦ (D.weight j : ℤ) * D.multidegree d H j
  have hf : ∀ j, 0 ≤ f j := fun j ↦ mul_nonneg (Int.natCast_nonneg _) (hn j)
  have hs : ∑ j, f j = 1 := (D.lineDegree_eq_sum d H).symm.trans hd
  have hex : ∃ j, 0 < f j := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun j _ ↦ h j)
    omega
  obtain ⟨j,hj⟩ := hex
  have he : f j = 1 := le_antisymm
    ((Finset.single_le_sum (s := Finset.univ) (f := f) (fun i _ ↦ hf i)
      (Finset.mem_univ j)).trans_eq hs) hj
  have hw : 0 < (D.weight j : ℤ) := by exact_mod_cast D.weight_pos j
  have hm : 0 < D.multidegree d H j := pos_of_mul_pos_right hj hw.le
  have hm1 : D.multidegree d H j = 1 :=
    le_antisymm ((le_mul_of_one_le_left hm.le hw).trans_eq he) hm
  have hw1 : D.weight j = 1 := by
    simpa [f,hm1] using he
  have ho : ∀ k, k ≠ j → D.multidegree d H k = 0 := by
    have hz : ∑ k ∈ Finset.univ.erase j, f k = 0 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),hs,he,sub_self]
    intro k hk
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hf i)).mp hz k
      (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
    exact (mul_eq_zero.mp hk0).resolve_left (by exact_mod_cast (D.weight_pos k).ne')
  refine ⟨j,⟨hw1,hm1,ho⟩,fun k h ↦ ?_⟩
  by_contra hne
  exact zero_ne_one ((ho k hne).symm.trans h.2.1)

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
