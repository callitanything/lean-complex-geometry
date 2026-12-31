module

public import ComplexGeometry.Divisor.Weight.WeightedPower
public import ComplexGeometry.Divisor.Weight.WeightedOrder
public import ComplexGeometry.Divisor.Weight.WeightedDivisibility
public import ComplexGeometry.Fibration.Evaluation.Ratio.FiberFloor

/-!
# Whole-fiber divisibility

Two effective divisors are presented using a common component family.
For each power the largest removable multiple of the first divisor
is computed by the floor of a minimum of rational numbers.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] {ι : J → Type*}
  {L : ∀ j, LineCocycle E M (ι j)} {s : ∀ j, (L j).sections}
  {m a : J → ℕ} {A : LineCocycle E M κ} {u : A.sections}
  {ν : Type*} {N : LineCocycle E M ν} {v : N.sections}

theorem Presents.dividesSection_iff (hu : Presents L s m u) (hv : Presents L s a v)
    (ht : HasTransverseArcs L s) : DividesSection u v ↔ m ≤ a := by
  exact ⟨fun h ↦ hu.le_of_dividesSection hv ht h, fun h ↦ hu.dividesSection hv h⟩

variable [Nonempty J]

theorem Presents.pow_divides_pow_iff (hu : Presents L s m u) (hv : Presents L s a v)
    (ht : HasTransverseArcs L s) (hm : ∀ j, 0 < m j) (r k : ℕ) :
    DividesSection (A.powSection u r) (N.powSection v k) ↔ r ≤ fiberFloor m a k := by
  rw [(hu.pow r).dividesSection_iff (hv.pow k) ht, le_fiberFloor_iff a k hm]
  rfl

omit [Nonempty J] in
theorem Presents.divides_pow (hu : Presents L s m u) (hv : Presents L s a v)
    (hm : ∀ j, 0 < m j) (k : ℕ) :
    ∃ n : ℕ, DividesSection (N.powSection v k) (A.powSection u n) := by
  classical
  let n := ∑ j, k * a j
  refine ⟨n, (hv.pow k).dividesSection (hu.pow n) ?_⟩
  intro j
  have hj : k * a j ≤ n := by
    change k * a j ≤ ∑ i : J, k * a i
    exact Finset.single_le_sum (f := fun i : J ↦ k * a i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hn : n ≤ n * m j := by
    simpa using Nat.mul_le_mul_left n (hm j)
  exact hj.trans hn

end ComplexGeometry.LineCocycle
