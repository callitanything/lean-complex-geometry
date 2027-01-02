module

import ComplexGeometry.LineBundle.Tensor.Iso
public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import ComplexGeometry.LineBundle.Presentation
import ComplexGeometry.LineBundle.Morphism.Divisibility

/-!
# Canceling component weights

The section of the Hom line has the difference of the two sets
of weights when the denominator is nonzero on a dense set.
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

variable (L) in
/-- Subtracting weights and passing to a Hom line. -/
def weightedQuotientIso (hle : m ≤ a) :
    (weightedTensor L (a - m)).Iso ((weightedTensor L m).homLine (weightedTensor L a)) :=
  isoOfFactorEq _ _ (by
    have hh := hle
    let T := weightedTensor L m
    intro x
    filter_upwards [(T.domain (T.indexAt x)).isOpen.mem_nhds (T.mem_domain x)] with y hy
    have hn := T.factor_ne_zero (T.mem_domain y) hy
    have hp : T.factor (T.indexAt y) (T.indexAt x) y *
        (weightedTensor L (a - m)).factor ((weightedTensor L (a - m)).indexAt y)
          ((weightedTensor L (a - m)).indexAt x) y =
        (weightedTensor L a).factor ((weightedTensor L a).indexAt y)
          ((weightedTensor L a).indexAt x) y := by
      change (∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ m j) *
        (∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ (a - m) j) =
        ∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ a j
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      rw [← pow_add]
      change _ ^ (m j + (a j - m j)) = _
      rw [Nat.add_sub_of_le (hh j)]
    change (weightedTensor L (a - m)).factor ((weightedTensor L (a - m)).indexAt y)
        ((weightedTensor L (a - m)).indexAt x) y =
      T.factor (T.indexAt y) (T.indexAt x) y ^ (-1 : ℤ) *
        (weightedTensor L a).factor ((weightedTensor L a).indexAt y) ((weightedTensor L a).indexAt x) y
    rw [← hp]
    simp [zpow_neg, hn]
  )

theorem Presents.quotient (hu : Presents L s m u) (hv : Presents L s a v)
    (hle : m ≤ a) (hd : Dense {x | u.val x ≠ 0}) {g : A.Hom N} (hg : g.mapSections u = v) :
    Presents L s (a - m) g := by
  obtain ⟨e, he⟩ := hu
  obtain ⟨f, hf⟩ := hv
  let q := (weightedQuotientIso L hle).trans ((e.power (-1)).tensor f)
  refine ⟨q, ?_⟩
  apply eq_hom_of_mapSections_eq hd
  rw [hg]
  apply Subtype.ext
  funext x
  have he' := congrFun (congrArg Subtype.val he) x
  have hf' := congrFun (congrArg Subtype.val hf) x
  simp only [Iso.sectionsEquiv_apply, weightedSection_apply] at he' hf'
  have hprod : (∏ j, (s j).val x ^ m j) * (∏ j, (s j).val x ^ (a - m) j) =
      ∏ j, (s j).val x ^ a j := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← pow_add]
    change _ ^ (m j + (a j - m j)) = _
    rw [Nat.add_sub_of_le (hle j)]
  change ((e.hom.val x ^ (-1 : ℤ) * f.hom.val x) * 1 *
    (∏ j, (s j).val x ^ (a - m) j)) * u.val x = v.val x
  rw [← he', ← hf']
  simp only [zpow_neg, zpow_one]
  field_simp [e.ne_zero x]
  rw [← hprod]
  ring

end ComplexGeometry.LineCocycle
