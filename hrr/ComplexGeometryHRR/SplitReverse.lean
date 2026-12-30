/-
The zero and successor decompositions are adapted from
AtiyahSinger/Topology/SplitThomCharacteristicIdentity.lean,
Lean-Atiyah-Singer, revision 687bb244144ef6153199ae953fc63610221267e4.
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
Modified for lean-complex-geometry. Compare the inverse Todd series of a sum and its conjugate.
-/
module

public import ComplexGeometryHRR.LineReverse
public import AtiyahSinger.Topology.InverseToddOperations
public import AtiyahSinger.Topology.TrivialInverseTodd
public import AtiyahSinger.Topology.FiniteSumBundle

@[expose] public section

noncomputable section
namespace IndexInterop.Bar

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle

universe u v
variable {X : Type u} [TopologicalSpace X]

attribute [local instance] finiteSumTopology isFiniteRank_finiteSum sumTopology isFiniteRank_sum
  trivialTopology isFiniteRank_trivial

theorem series_iso {E : X → Type u} {F : X → Type v}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (h : ContinuousHermitianMetric E) (k : ContinuousHermitianMetric F) (e : Iso E F) :
    series (inverseToddClassComponent E h) = series (inverseToddClassComponent F k) :=
  congrArg series (funext (inverseToddClassComponent_eq_of_iso E h F k e))

theorem series_sum {E F : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [TopologicalSpace (TotalSpace Unit F)] [IsFiniteRank F]
    (h : ContinuousHermitianMetric E) (k : ContinuousHermitianMetric F) :
    series (inverseToddClassComponent (E ×ᵇ F) (h.sum k)) =
      series (inverseToddClassComponent E h) * series (inverseToddClassComponent F k) := by
  rw [← series_cup]
  exact congrArg series (funext (inverseToddClassComponent_sum E h F k))

variable [CompactSpace X] [T2Space X]

/-- The series of a direct sum of lines, including the rank zero case. -/
theorem finite_product (n : ℕ) (L : Fin n → X → Type u)
    [∀ i x, AddCommGroup (L i x)] [∀ i x, Module ℂ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (L i))] [∀ i, IsFiniteRank (L i)]
    (h : ∀ i, ContinuousHermitianMetric (L i)) :
    series (inverseToddClassComponent (FiniteSum n L) (ContinuousHermitianMetric.finiteSum h)) =
      ∏ i, series (inverseToddClassComponent (L i) (h i)) := by
  induction n with
  | zero =>
    let Z := Bundle.Trivial X (Fin 0 → ℂ)
    let hZ := (nonempty_continuousHermitianMetric Z).some
    rw [series_iso _ hZ (finiteSumZeroIso L), Fin.prod_univ_zero]
    apply PowerSeries.ext
    intro j
    rw [series, PowerSeries.coeff_mk, inverseToddClassComponent_trivial,
      singularEvenCohomologyOf_degreeTwoPow, map_zero]
    cases j <;> simp
  | succ n ih =>
    let k := ContinuousHermitianMetric.finiteSum (fun i : Fin n ↦ h i.succ)
    rw [series_iso _ ((h 0).sum k) (finiteSumSuccIso n L), series_sum, Fin.prod_univ_succ]
    exact congrArg (series (inverseToddClassComponent (L 0) (h 0)) * ·)
      (ih (fun i ↦ L i.succ) (fun i ↦ h i.succ))

/-- Conjugation commutes with the given finite sum on the same underlying vectors. -/
def finite_conjugate (n : ℕ) (L : Fin n → X → Type u)
    [∀ i x, AddCommGroup (L i x)] [∀ i x, Module ℂ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (L i))] :
    Iso (fun x ↦ Bar (FiniteSum n L x)) (FiniteSum n (fun i x ↦ Bar (L i x))) where
  linearEquiv _ :=
    { toFun := fun v ↦ v
      invFun := fun v ↦ v
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  continuous_total := continuous_id
  continuous_symm := continuous_id

theorem series_split {E : X → Type u}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
    (h : ContinuousHermitianMetric E) (hb : ContinuousHermitianMetric (fun x ↦ Bar (E x)))
    (n : ℕ) (L : Fin n → X → Type u)
    [∀ i x, AddCommGroup (L i x)] [∀ i x, Module ℂ (L i x)]
    [∀ i, TopologicalSpace (TotalSpace Unit (L i))] [∀ i, IsFiniteRank (L i)]
    (hr : ∀ i x, Module.finrank ℂ (L i x) = 1) (e : Iso E (FiniteSum n L)) :
    series (inverseToddClassComponent (fun x ↦ Bar (E x)) hb) =
      PowerSeries.rescale (-1) (series (inverseToddClassComponent E h)) := by
  let k := fun i ↦ (nonempty_continuousHermitianMetric (L i)).some
  let kb := fun i ↦ (nonempty_continuousHermitianMetric (fun x ↦ Bar (L i x))).some
  let f := (map E e).trans (finite_conjugate n L)
  rw [series_iso hb (ContinuousHermitianMetric.finiteSum kb) f,
    series_iso h (ContinuousHermitianMetric.finiteSum k) e,
    finite_product, finite_product, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ series_line (L i) (k i) (kb i) (hr i)

end IndexInterop.Bar
