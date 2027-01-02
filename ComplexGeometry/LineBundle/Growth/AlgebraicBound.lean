module

import ComplexGeometry.LineBundle.Growth.InitialProducts
public import ComplexGeometry.LineBundle.Meromorphic.HomogeneousProducts
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import ComplexGeometry.LineBundle.Growth.Powers
import ComplexGeometry.LineBundle.Meromorphic.IndependentRatios
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Growth in any line bundle is bounded by the algebraic dimension
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module Radial

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [ConnectedSpace M] {k : ℕ}

private theorem card_initial_le_of_algebraicDimension_le {J : Type*} [Fintype J]
    (m : MonomialOrder J) (p : (J → ℂ) → M) (j : ι) (N : ℕ)
    (hk : algebraicDimension E M ≤ (k : Cardinal)) :
    Nat.card (indices m (fun s : L.sections ↦ L.coeff s.val j ∘ p) N) ≤ (N + 1) ^ k := by
  refine card_exponents_le (fun a ha ↦ coordinate_bound m _ N ⟨a, ha⟩) ?_
  intro a ha n b hb hi
  let v : Fin (n + 1) → J →₀ ℕ := Fin.cons a b
  have hv (i) : v i ∈ indices m (fun s : L.sections ↦ L.coeff s.val j ∘ p) N :=
    Fin.cases ha (fun i ↦ by simpa [v] using hb i) i
  choose s hs using fun i ↦ (hv i).2
  have hl := independent_products_of_initial s j p hs (by simpa [v] using hi)
  have hn : s 0 ≠ 0 := by
    intro hz
    let e : Fin (n + 1) → ℕ := Fin.cons 1 (fun _ ↦ 0)
    have he : ∑ i, e i = 1 := by simp [e, Fin.sum_univ_succ]
    apply (hl 1).ne_zero ⟨e, he⟩
    apply Subtype.ext
    funext x
    simp [homogeneousProduct, Fin.prod_univ_succ, e, hz]
  have ht := algebraicIndependent_of_homogeneousProducts s (L.dense_nonzero hn) hl
  have hle : (n : Cardinal) ≤ algebraicDimension E M := by
    simpa only [Cardinal.mk_fin, algebraicDimension] using ht.cardinalMk_le_trdeg
  exact Nat.cast_le.mp (hle.trans hk)

/-- Uniform in all powers of the given line, including the zeroth power. -/
theorem exists_power_bound_of_algebraicDimension_le [CompactSpace M] [T2Space M]
    (L : LineCocycle E M ι) (hk : algebraicDimension E M ≤ (k : Cardinal)) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) ^ k := by
  apply L.exists_power_bound_of_indices
  intro P m N _
  exact card_initial_le_of_algebraicDimension_le (L := L.power m)
    MonomialOrder.lex P.param P.index N hk

end ComplexGeometry.LineCocycle
