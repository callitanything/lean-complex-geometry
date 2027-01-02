module

public import ComplexGeometry.Surface.OneForm.Divisor.Divisibility
import ComplexGeometry.Surface.Divisor.Component.WeightIncrease
import ComplexGeometry.Divisor.Structure.DivisorSum
public import ComplexGeometry.Surface.Divisor.Component.WeightedComponents
import ComplexGeometry.Divisor.Reduced.ReducedDivision

/-!
# A maximal divisor of a one-form bounded by a nonzero exterior product
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type} {D : LineCocycle E X ι} {s : D.sections}
  {α β : holomorphicOneForms E X}
  {b : Basis (Fin 2) ℂ E}

/-- Maximize the sum of orders on the original transversals. The bound
comes from the exterior product with the other form. -/
theorem exists_maximal_dividesForm (T : IsCompactDivisor (L := (canonicalLine E X).power 1) (wedge b α β)) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), Dense {x | s.val x ≠ 0} ∧
      DividesForm s α ∧ ∀ C : ↥(divisorComponents (L := (canonicalLine E X).power 1)
        (wedge b α β)), ¬ DividesForm
          (D.tensorSections (T.equations.line C) s (T.equations.sectionAt C)) α := by
  classical
  let := T.finite.fintype
  let P (k : ℕ) := ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections),
    Dense {x | s.val x ≠ 0} ∧ DividesForm s α ∧ ∑ C, T.weightOn C s = k
  let N := ∑ C, T.weightOn C (K := (canonicalLine E X).power 1) (wedge b α β)
  have hb (k : ℕ) (hk : P k) : k ≤ N := by
    obtain ⟨_,_,_,hd,h,rfl⟩ := hk
    exact T.sum_weightOn_le_of_dividesSection (h.divides_wedge hd b β)
  let a := scalarSection (1 : HolomorphicFunction E X)
  have ha : Dense {x | a.val x ≠ 0} :=
    dense_univ.mono fun _ _ ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
  have hp : P (∑ C, T.weightOn C a) :=
    ⟨_,_,a,ha,dividesForm_one α,rfl⟩
  let n := Nat.findGreatest P N
  have hn : P n := Nat.findGreatest_spec (P := P) (hb _ hp) hp
  obtain ⟨ι,D,s,hd,h,he⟩ := hn
  refine ⟨ι,D,s,hd,h,?_⟩
  intro C hC
  have hs : {x | s.val x = 0} ⊆ {x | (wedge b α β).val x = 0} := by
    intro x hx
    change (wedge b α β).val x = 0
    rw [wedge_apply,h.zero x hx]
    simp
  have hn' : P (n+1) := ⟨_,_,_,
    dense_nonzero_tensorSections hd (T.equations.reduced C).dense_nonzero,hC,
    (T.sum_weightOn_tensor_component C hs).trans (congrArg (· + 1) he)⟩
  exact (Nat.not_succ_le_self n) (Nat.le_findGreatest (P := P) (hb _ hn') hn')

end ComplexGeometry.holomorphicOneForms
