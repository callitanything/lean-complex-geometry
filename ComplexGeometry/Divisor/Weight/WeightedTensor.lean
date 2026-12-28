module

public import ComplexGeometry.LineBundle.Section.Power.Root
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Weighted tensor products indexed by a finite type

The index of a frame is one choice per component. At a point where
frames coexist one can multiply all fixed coefficients.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] {ι : J → Type*}
  (L : ∀ j, LineCocycle E M (ι j)) (s : ∀ j, (L j).sections)
  (m : J → ℕ)

/-- The tensor product with the prescribed nonnegative exponents. -/
def weightedTensor : LineCocycle E M (∀ j, ι j) where
  domain i := ⟨{x | ∀ j, x ∈ (L j).domain (i j)}, by
    convert isOpen_iInter_of_finite (fun j ↦ ((L j).domain (i j)).isOpen) using 1
    ext x
    simp
  ⟩
  indexAt x j := (L j).indexAt x
  mem_domain := by
    intro x j
    exact (L j).mem_domain x
  factor i k x := ∏ j, (L j).factor (i j) (k j) x ^ m j
  regular := by
    intro i k x hx
    apply ContMDiffWithinAt.prod
    intro j hj
    apply (((L j).regular (i j) (k j)).mono ?_ x hx).pow
    intro y hy
    exact ⟨hy.1 j, hy.2 j⟩
  self := by
    intro i x hx
    apply Finset.prod_eq_one
    intro j hj
    rw [(L j).self (i j) x (hx j), one_pow]
  comp := by
    intro i k l x hi hk hl
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← mul_pow, (L j).comp (i j) (k j) (l j) x (hi j) (hk j) (hl j)]

theorem coeff_weightedTensor (i : ∀ j, ι j) (x : M) :
    (weightedTensor L m).coeff (fun z ↦ ∏ j, (s j).val z ^ m j) i x =
      ∏ j, (L j).coeff (s j).val (i j) x ^ m j := by
  simp [LineCocycle.coeff, weightedTensor, mul_pow, Finset.prod_mul_distrib]

/-- Product of sections in the weighted tensor line. -/
def weightedSection : (weightedTensor L m).sections :=
  ⟨fun x ↦ ∏ j, (s j).val x ^ m j, by
    apply (weightedTensor L m).mem_sections_iff.mpr
    intro i x hx
    have he : (weightedTensor L m).coeff (fun z ↦ ∏ j, (s j).val z ^ m j) i =
        fun z ↦ ∏ j, (L j).coeff (s j).val (i j) z ^ m j := by
      funext z
      exact coeff_weightedTensor L s m i z
    rw [he]
    apply ContMDiffWithinAt.prod
    intro j hj
    apply (((L j).mem_sections_iff.mp (s j).property (i j)).mono ?_ x hx).pow
    intro z hz
    exact hz j
  ⟩

theorem weightedSection_apply (x : M) :
    (weightedSection L s m).val x = ∏ j, (s j).val x ^ m j := by
  rfl

/-- Presentation by component equations up to an isomorphism of lines. -/
def Presents {A : LineCocycle E M κ} (u : A.sections) : Prop :=
  ∃ e : (weightedTensor L m).Iso A, e.sectionsEquiv (weightedSection L s m) = u

end ComplexGeometry.LineCocycle
