module

public import ComplexGeometry.Analysis.FrechetHodge.EvenOdd
public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Index of the even-to-odd Hodge operator

Degreewise finite cohomology and eventual vanishing of the harmonic spaces
make the actual kernel and cokernel finite dimensional. The index is then the
finite sum of the even dimensions minus the odd dimensions.
-/

@[expose] public noncomputable section
open ANNS.ChapterIII.FrechetHodge ComplexGeometry.FrechetOperator
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

namespace ComplexGeometry.FrechetOperator
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
variable (P : ∀ i, Submodule ℂ (V i)) (k : ℕ)

def truncated (hz : ∀ i, k ≤ i → P i = ⊥) :
    (Submodule.pi Set.univ P) ≃ₗ[ℂ] (∀ i : Fin k, P i) where
  toFun x i := ⟨x.val i, (Submodule.mem_pi.mp x.property) i (Set.mem_univ _)⟩
  invFun x := ⟨fun i ↦ if h : i < k then (x ⟨i,h⟩).val else 0, by
    rw [Submodule.mem_pi]
    intro i _
    split_ifs with h
    · exact (x ⟨i,h⟩).property
    · exact (P i).zero_mem⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp
    split_ifs with hi
    · rfl
    · have hp := (Submodule.mem_pi.mp x.property) i (Set.mem_univ _)
      rw [hz i (Nat.le_of_not_gt hi), Submodule.mem_bot] at hp
      exact hp.symm
  right_inv x := by
    funext i
    apply Subtype.ext
    simp
  map_add' x y := by ext i; rfl
  map_smul' a x := by ext i; rfl

variable (C : ComplexData)

theorem evenFinite (hf : FiniteCohomology C) (k : ℕ)
    (hz : ∀ i, k ≤ i → Harmonic C (evenDegree i) = ⊥) :
    FiniteDimensional ℂ (evenHarmonic C) := by
  let : ∀ i : Fin k, FiniteDimensional ℂ (Harmonic C (evenDegree i)) :=
    fun i ↦ harmonic_finite C _ hf
  exact Module.Finite.equiv (truncated (fun i ↦ Harmonic C (evenDegree i)) k hz).symm

theorem oddFinite (hf : FiniteCohomology C) (k : ℕ)
    (hz : ∀ i, k ≤ i → Harmonic C (evenDegree i + 1) = ⊥) :
    FiniteDimensional ℂ (oddHarmonic C) := by
  let : ∀ i : Fin k, FiniteDimensional ℂ (Harmonic C (evenDegree i + 1)) :=
    fun i ↦ harmonic_finite C _ hf
  exact Module.Finite.equiv (truncated (fun i ↦ Harmonic C (evenDegree i + 1)) k hz).symm


theorem kernelFinite (hf : FiniteCohomology C) (k : ℕ)
    (hz : ∀ i, k ≤ i → Harmonic C (evenDegree i) = ⊥) :
    FiniteDimensional ℂ (operator C).ker := by
  let := evenFinite C hf k hz
  exact Module.Finite.equiv (kernelHarmonic C).symm

theorem cokernelFinite (h : Regular C) (hf : FiniteCohomology C) (k : ℕ)
    (hz : ∀ i, k ≤ i → Harmonic C (evenDegree i + 1) = ⊥) :
    FiniteDimensional ℂ (OddForms C ⧸ (operator C).range) := by
  let := oddFinite C hf k hz
  exact Module.Finite.equiv (cokernelHarmonic C h hf).symm

theorem evenFinrank (hf : FiniteCohomology C) (k : ℕ)
    (hz : ∀ i, k ≤ i → Harmonic C (evenDegree i) = ⊥) :
    Module.finrank ℂ (evenHarmonic C) =
      ∑ i : Fin k, Module.finrank ℂ (Harmonic C (evenDegree i)) := by
  let : ∀ i : Fin k, FiniteDimensional ℂ (Harmonic C (evenDegree i)) :=
    fun i ↦ harmonic_finite C _ hf
  exact (truncated (fun i ↦ Harmonic C (evenDegree i)) k hz).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)

theorem oddFinrank (hf : FiniteCohomology C) (k : ℕ)
    (hz : ∀ i, k ≤ i → Harmonic C (evenDegree i + 1) = ⊥) :
    Module.finrank ℂ (oddHarmonic C) =
      ∑ i : Fin k, Module.finrank ℂ (Harmonic C (evenDegree i + 1)) := by
  let : ∀ i : Fin k, FiniteDimensional ℂ (Harmonic C (evenDegree i + 1)) :=
    fun i ↦ harmonic_finite C _ hf
  exact (truncated (fun i ↦ Harmonic C (evenDegree i + 1)) k hz).finrank_eq.trans
    (Module.finrank_pi_fintype ℂ)

theorem index_eq (h : Regular C) (hf : FiniteCohomology C) (k : ℕ)
    (he : ∀ i, k ≤ i → Harmonic C (evenDegree i) = ⊥)
    (ho : ∀ i, k ≤ i → Harmonic C (evenDegree i + 1) = ⊥) :
    (operator C).index = ∑ i : Fin k,
      ((Module.finrank ℂ (Harmonic C (evenDegree i)) : ℤ) -
        (Module.finrank ℂ (Harmonic C (evenDegree i + 1)) : ℤ)) := by
  rw [LinearMap.index_eq_finrank_sub, (kernelHarmonic C).finrank_eq,
    (cokernelHarmonic C h hf).finrank_eq, evenFinrank C hf k he, oddFinrank C hf k ho]
  simp only [Nat.cast_sum, Finset.sum_sub_distrib]

end ComplexGeometry.FrechetOperator
