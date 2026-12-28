module

public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.Divisor.Arc.ArcOrder

/-!
# Reading one multiplicity on an arc

Use one transverse arc per component. No transversality at the
intersections between components is needed.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] {ι : J → Type*}
  {L : ∀ j, LineCocycle E M (ι j)} {s : ∀ j, (L j).sections}
  {m a : J → ℕ} {A : LineCocycle E M κ} {u : A.sections}
  {ν : Type*} {N : LineCocycle E M ν} {v : N.sections}

/-- For each component a smooth point away from the others is witnessed by an arc. -/
def HasTransverseArcs (L : ∀ j, LineCocycle E M (ι j)) (s : ∀ j, (L j).sections) : Prop :=
  ∀ j, ∃ c : ℂ → M, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 ∧
    (L j).orderAlong (s j) c = 1 ∧ ∀ i, i ≠ j → (s i).val (c 0) ≠ 0

theorem Presents.orderAlong (h : Presents L s m u) {c : ℂ → M}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) {j : J}
    (hj : (L j).orderAlong (s j) c = 1) (hu : ∀ i, i ≠ j → (s i).val (c 0) ≠ 0) :
    A.orderAlong u c = (m j : ℕ∞) := by
  classical
  obtain ⟨e, he⟩ := h
  rw [← he, e.orderAlong_eq _ hc]
  let f (i : J) : ℂ → ℂ := (L i).coeff (s i).val ((L i).indexAt (c 0)) ∘ c
  let G : ℂ → ℂ := fun z ↦ ∏ i ∈ Finset.univ.erase j, f i z ^ m i
  have hf (i : J) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f i) 0 :=
    (((L i).mem_sections_iff_at_index.mp (s i).property) (c 0)).comp 0 hc
  have hG : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ G 0 := by
    apply ContMDiffAt.prod
    intro i hi
    exact (hf i).pow (m i)
  have hG0 : G 0 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
    exact pow_ne_zero _ (by simpa [f] using hu i hne)
  have heq : ((weightedTensor L m).coeff (weightedSection L s m).val
      ((weightedTensor L m).indexAt (c 0)) ∘ c) =
      (fun z ↦ f j z ^ m j * G z) := by
    funext z
    change (weightedTensor L m).coeff (fun x ↦ ∏ i, (s i).val x ^ m i)
      (fun i ↦ (L i).indexAt (c 0)) (c z) = _
    rw [coeff_weightedTensor]
    exact (Finset.mul_prod_erase Finset.univ (fun i ↦ f i z ^ m i) (Finset.mem_univ j)).symm
  change curveOrderAt _ 0 = _
  rw [heq, curveOrderAt_mul ((hf j).pow (m j)) hG,
    curveOrderAt_pow (hf j), (curveOrderAt_eq_zero hG).mpr hG0]
  change curveOrderAt (f j) 0 = 1 at hj
  rw [hj]
  simp

theorem Presents.le_of_dividesSection (hu : Presents L s m u) (hv : Presents L s a v)
    (ht : HasTransverseArcs L s) (hd : DividesSection u v) : m ≤ a := by
  intro j
  obtain ⟨c, hc, hj, hn⟩ := ht j
  have hh := hd.le_orderAlong hc
  rw [hu.orderAlong hc hj hn, hv.orderAlong hc hj hn] at hh
  exact ENat.natCast_le_natCast.mp hh

end ComplexGeometry.LineCocycle
