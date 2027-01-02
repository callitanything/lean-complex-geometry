module

import ComplexGeometry.Analysis.FrechetHodge.Index
public import ANNS.ChapterIII.CompactDolbeaultHodge
public import ANNS.ChapterIII.ExcessDolbeault
public import ComplexGeometry.Analysis.FrechetHodge.EvenOdd
public import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Index of the Dolbeault operator on a compact complex manifold

The even-to-odd operator is the actual differential plus formal adjoint on
the product of spaces of smooth forms. The finite index formula uses no Kähler hypothesis.

The space and the fibers lie in `Type` as in the holomorphic bundle presentation.
The atlas has pure dimension `n`. Both the base and bundle metrics enter the operator.
-/

public noncomputable section
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.FrechetHodge
open ComplexGeometry.FrechetOperator Module
open HolBundle.Presentation
open scoped BigOperators

namespace ComplexGeometry.DolIndex

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
variable {n r : ℕ} {A : Atlas X}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ANNS.ChapterIII.ComplexTangent.H r) V)]
variable {P : HolBundle.Presentation A V r} {b : A.Pure n}
variable (g : Fundamental.Metric b) (h : P.Metric)
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

/-- The bundle-valued Dolbeault complex in fixed holomorphic degree `p`, with base metric
`g`, bundle metric `h` and the canonical topology on forms. -/
abbrev complex (p : ℕ) := Hodge.dolComplex g h (FormTopology.canonical P) p

open Hodge Hodge.DisplayProbe

@[expose] def harmonicDol (p q : ℕ) : Harmonic (complex g h p) q ≃ₗ[ℂ]
    Dolbeault.Dol P p q :=
  (harmonicIso (complex g h p) q
    (LaplaceChart.box_regular g h (FormTopology.canonical P) p)
    (finite_complex g h (FormTopology.canonical P) p)).trans
      ((FormTopology.canonical P).algebraic p q)

private theorem harmonic_vanish (p q : ℕ) (hq : n < q) : Harmonic (complex g h p) q = ⊥ := by
  have : Subsingleton (Dolbeault.Dol P p q) := Hodge.dol_excess b (Or.inr hq)
  have : Subsingleton (Harmonic (complex g h p) q) := (harmonicDol g h p q).injective.subsingleton
  apply le_antisymm ?_ bot_le
  intro x hx
  change x = 0
  exact congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : Harmonic (complex g h p) q) 0)

private theorem index_paired (p : ℕ) :
    (operator (complex g h p)).index = ∑ i : Fin (n+1),
      ((Module.finrank ℂ (Dolbeault.Dol P p (evenDegree i)) : ℤ) -
        (Module.finrank ℂ (Dolbeault.Dol P p (evenDegree i + 1)) : ℤ)) := by
  have reg := LaplaceChart.box_regular g h (FormTopology.canonical P) p
  have fin := finite_complex g h (FormTopology.canonical P) p
  have he : ∀ i, n+1 ≤ i → Harmonic (complex g h p) (evenDegree i) = ⊥ := by
    intro i hi
    apply harmonic_vanish g h p
    rw [evenDegree_eq]
    omega
  have ho : ∀ i, n+1 ≤ i → Harmonic (complex g h p) (evenDegree i+1) = ⊥ := by
    intro i hi
    apply harmonic_vanish g h p
    rw [evenDegree_eq]
    omega
  rw [index_eq (complex g h p) reg fin (n+1) he ho]
  apply Finset.sum_congr rfl
  intro i _
  rw [(harmonicDol g h p (evenDegree i)).finrank_eq,
    (harmonicDol g h p (evenDegree i+1)).finrank_eq]

private theorem paired_sum (a : ℕ → ℤ) (k : ℕ) :
    (∑ i : Fin k, (a (evenDegree i) - a (evenDegree i + 1))) =
      ∑ q ∈ Finset.range (2*k), (-1 : ℤ)^q * a q := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ a (evenDegree i) - a (evenDegree i + 1))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    simp [evenDegree_eq, pow_add]
    ring

theorem kernel_finite (p : ℕ) : FiniteDimensional ℂ (operator (complex g h p)).ker := by
  apply kernelFinite (complex g h p) (finite_complex g h (FormTopology.canonical P) p) (n+1)
  intro i hi
  apply harmonic_vanish g h p
  rw [evenDegree_eq]
  omega

theorem cokernel_finite (p : ℕ) :
    FiniteDimensional ℂ (OddForms (complex g h p) ⧸ (operator (complex g h p)).range) := by
  apply cokernelFinite (complex g h p) (LaplaceChart.box_regular g h (FormTopology.canonical P) p)
    (finite_complex g h (FormTopology.canonical P) p) (n+1)
  intro i hi
  apply harmonic_vanish g h p
  rw [evenDegree_eq]
  omega

/-- On a compact Hausdorff complex manifold of dimension `n`, the index at fixed
holomorphic degree `p` is the alternating sum of Dolbeault dimensions for `0 ≤ q ≤ n`. -/
theorem index_eq_sum (p : ℕ) :
    (operator (complex g h p)).index = ∑ q ∈ Finset.range (n+1),
      (-1 : ℤ)^q * (finrank ℂ (Dolbeault.Dol P p q) : ℤ) := by
  calc
    _ = ∑ q ∈ Finset.range (2*(n+1)),
        (-1 : ℤ)^q * (finrank ℂ (Dolbeault.Dol P p q) : ℤ) := by
      rw [index_paired g h p]
      exact paired_sum (fun q ↦ (finrank ℂ (Dolbeault.Dol P p q) : ℤ)) (n+1)
    _ = ∑ q ∈ Finset.range (n+1),
        (-1 : ℤ)^q * (finrank ℂ (Dolbeault.Dol P p q) : ℤ) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro q hq hn
      have hqn : n < q := by simp only [Finset.mem_range, not_lt] at hn; omega
      have : Subsingleton (Dolbeault.Dol P p q) := Hodge.dol_excess b (Or.inr hqn)
      simp [finrank_zero_of_subsingleton]

theorem operator_form (p i : ℕ) (u : EvenForms (complex g h p)) :
    (FormTopology.canonical P).readForm p (evenDegree i + 1)
      (operator (complex g h p) u i) =
    P.dbar ⊤ p (evenDegree i) ((FormTopology.canonical P).readForm p (evenDegree i) (u i)) +
      Hodge.dagger g h p (evenDegree i+1)
        ((FormTopology.canonical P).readForm p (evenDegree (i+1)) (u (i+1))) := by
  rfl

end ComplexGeometry.DolIndex
