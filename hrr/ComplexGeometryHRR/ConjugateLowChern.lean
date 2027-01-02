module

public import ComplexGeometryHRR.ToddFirstClass
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-! The first two rational Chern classes of a conjugate finite-rank bundle. -/
noncomputable section
namespace IndexInterop
open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E) (hb : ContinuousHermitianMetric (fun x ↦ Bar (E x)))
  (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r)

include r hr in
/-- Conjugation negates the first rational Chern class. -/
theorem conjugate_rationalChern_one :
    rationalChern (fun x ↦ Bar (E x)) hb 1 = - rationalChern E h 1 := by
  have ht := (Bar.reverse_iff.mp (Bar.todd_series E h hb r hr)) 1
  have ht' : toddClassComponent (fun x ↦ Bar (E x)) hb 1 = -toddClassComponent E h 1 := by
    simpa using ht
  calc
    _ = (2 : ℕ) • toddClassComponent (fun x ↦ Bar (E x)) hb 1 :=
      (two_smul_todd_one _ hb).symm
    _ = -((2 : ℕ) • toddClassComponent E h 1) := by rw [ht']; simp
    _ = _ := congrArg Neg.neg (two_smul_todd_one E h)

include r hr in
/-- Conjugation preserves the second rational Chern class. -/
theorem conjugate_rationalChern_two :
    rationalChern (fun x ↦ Bar (E x)) hb 2 = rationalChern E h 2 := by
  have ht := (Bar.reverse_iff.mp (Bar.todd_series E h hb r hr)) 2
  have ht' : toddClassComponent (fun x ↦ Bar (E x)) hb 2 = toddClassComponent E h 2 := by
    simpa using ht
  have hc := conjugate_rationalChern_one E h hb r hr
  have ha := twelve_smul_todd_two E h
  have hb' := twelve_smul_todd_two (fun x ↦ Bar (E x)) hb
  rw [ht', hc] at hb'
  have hs : singularCohomologyEvenCup ℚ X 1 1 (-rationalChern E h 1) (-rationalChern E h 1) =
      singularCohomologyEvenCup ℚ X 1 1 (rationalChern E h 1) (rationalChern E h 1) := by
    simp
  rw [hs] at hb'
  exact add_left_cancel (hb'.symm.trans ha)

end IndexInterop
