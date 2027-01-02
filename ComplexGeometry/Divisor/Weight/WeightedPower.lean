module

public import ComplexGeometry.Divisor.Weight.WeightedTensor
public import Mathlib.Algebra.GCDMonoid.Finset
public import ComplexGeometry.LineBundle.Section.Power.Root

/-!
# Powers and roots from a presentation by component sections

Divide weights to get a root. The operation preserves the actual
section under a line isomorphism, even at points of intersection.
-/

public section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M J κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [Fintype J] {ι : J → Type*}
  {L : ∀ j, LineCocycle E M (ι j)} {s : ∀ j, (L j).sections}
  {m a : J → ℕ} {A : LineCocycle E M κ} {u : A.sections}

private noncomputable def weightedPowerIso (L : ∀ j, LineCocycle E M (ι j)) (m : J → ℕ) (k : ℕ) :
    ((weightedTensor L m).power k).Iso (weightedTensor L (fun j ↦ k * m j)) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    change (∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ m j) ^ (k : ℤ) =
      ∏ j, (L j).factor ((L j).indexAt y) ((L j).indexAt x) y ^ (k * m j)
    rw [zpow_natCast, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j hj
    rw [← pow_mul, Nat.mul_comm])

theorem presents_weightedSection (L : ∀ j, LineCocycle E M (ι j))
    (s : ∀ j, (L j).sections) (m : J → ℕ) : Presents L s m (weightedSection L s m) := by
  exact ⟨Iso.refl _, by
    apply Subtype.ext
    funext x
    simp [Iso.sectionsEquiv_apply, Iso.refl]⟩

theorem Presents.pow (h : Presents L s m u) (k : ℕ) :
    Presents L s (fun j ↦ k * m j) (A.powSection u k) := by
  obtain ⟨e, he⟩ := h
  let q := weightedPowerIso L m k
  refine ⟨q.symm.trans (e.power k), ?_⟩
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Iso.sectionsEquiv_apply, weightedSection_apply] at hh
  change ((e.power k).hom.val x * q.symm.hom.val x) *
    (∏ j, (s j).val x ^ (k * m j)) = u.val x ^ k
  have hq : q.hom.val x = 1 := rfl
  simp only [Iso.symm_hom_apply, hq, inv_one, mul_one, Iso.power, zpow_natCast]
  rw [← hh, mul_pow, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [← pow_mul, Nat.mul_comm]

theorem Presents.hasSectionRoot (h : Presents L s m u) {n : ℕ} (hd : ∀ j, n ∣ m j) :
    A.HasSectionRoot u n := by
  classical
  choose q hq using hd
  have heq : m = fun j ↦ n * q j := by
    funext j
    exact hq j
  obtain ⟨e, he⟩ := h
  subst m
  let qiso := weightedPowerIso L q n
  apply hasSectionRoot_of_presentation (a := weightedSection L s q) (qiso.trans e)
  apply Subtype.ext
  funext x
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Iso.sectionsEquiv_apply, weightedSection_apply] at hh
  change (e.hom.val x * 1) * (∏ j, (s j).val x ^ q j) ^ n = u.val x
  rw [mul_one, ← Finset.prod_pow]
  have hp : (∏ j, ((s j).val x ^ q j) ^ n) = ∏ j, (s j).val x ^ (n * q j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [← pow_mul, Nat.mul_comm]
  rw [hp]
  exact hh

theorem Presents.hasSectionRoot_gcd (h : Presents L s m u) :
    A.HasSectionRoot u (Finset.univ.gcd m) := by
  apply h.hasSectionRoot
  intro j
  exact Finset.gcd_dvd (Finset.mem_univ j)

end ComplexGeometry.LineCocycle
