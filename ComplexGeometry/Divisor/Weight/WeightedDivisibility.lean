module

public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.LineBundle.Tensor.Adjoint

/-!
# Dividing products of component sections

Weights can be subtracted on the nose. The resulting homomorphism is
defined across the intersections of the vanishing loci.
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

theorem dividesSection_tensorSections (u : A.sections) (v : N.sections) :
    DividesSection u (A.tensorSections N u v) := by
  refine ⟨(A.tensorHomInsertion N).sectionsEquiv v, ?_⟩
  apply Subtype.ext
  funext x
  simp [Hom.mapSections_apply, Iso.sectionsEquiv_apply, tensorSections, mul_comm]

theorem dividesSection_weightedSection (L : ∀ j, LineCocycle E M (ι j))
    (s : ∀ j, (L j).sections) (h : m ≤ a) :
    DividesSection (weightedSection L s m) (weightedSection L s a) := by
  let T := weightedTensor L m
  let R := weightedTensor L (a - m)
  let q : (T.tensor R).Iso (weightedTensor L a) := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    change (∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ m j) *
      (∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ (a - m) j) =
      ∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ a j
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_add]
    change _ ^ (m j + (a j - m j)) = _
    rw [Nat.add_sub_of_le (h j)])
  have hd := dividesSection_tensorSections (weightedSection L s m) (weightedSection L s (a - m))
  have hq : q.sectionsEquiv (T.tensorSections R (weightedSection L s m) (weightedSection L s (a - m))) =
      weightedSection L s a := by
    apply Subtype.ext
    funext x
    simp only [Iso.sectionsEquiv_apply, weightedSection_apply]
    change 1 * ((∏ j, (s j).val x ^ m j) * (∏ j, (s j).val x ^ (a - m) j)) = _
    rw [one_mul, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [← pow_add]
    change _ ^ (m j + (a j - m j)) = _
    rw [Nat.add_sub_of_le (h j)]
  have hqdiv : DividesSection (T.tensorSections R (weightedSection L s m) (weightedSection L s (a - m)))
      (weightedSection L s a) := ⟨q.hom, hq⟩
  exact hd.trans hqdiv

theorem Presents.dividesSection (hu : Presents L s m u) (hv : Presents L s a v)
    (h : m ≤ a) : DividesSection u v := by
  obtain ⟨eu, heu⟩ := hu
  obtain ⟨ev, hev⟩ := hv
  have h₁ : DividesSection u (weightedSection L s m) := by
    refine ⟨eu.symm.hom, ?_⟩
    rw [← heu]
    exact eu.sectionsEquiv.symm_apply_apply _
  have h₂ : DividesSection (weightedSection L s a) v := ⟨ev.hom, hev⟩
  exact (h₁.trans (dividesSection_weightedSection L s h)).trans h₂

end ComplexGeometry.LineCocycle
