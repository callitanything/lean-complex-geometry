module

public import Mathlib.RingTheory.Polynomial.Vieta
public import ComplexGeometry.Analysis.Disc.Trace.ArgumentPrinciple

/-!
# The monic polynomial of the zeros inside a disc
-/

@[expose] public noncomputable section

open Filter Metric Set Polynomial
open scoped Topology

namespace ComplexGeometry.IsWeierstrassDisc

variable {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (h : IsWeierstrassDisc f c r)

/-- The polynomial with exactly the prescribed multiplicities, including at
collisions. The product over a zero-free disc is one. -/
def polynomial : ℂ[X] := ∏ z ∈ h.zeros, (X - C z) ^ analyticOrderNatAt f z

theorem monic_polynomial : h.polynomial.Monic :=
  monic_prod_of_monic _ _ fun z _ ↦ (monic_X_sub_C z).pow _

theorem natDegree_polynomial : h.polynomial.natDegree = h.degree := by
  rw [polynomial, natDegree_prod_of_monic _ _ fun z _ ↦ (monic_X_sub_C z).pow _]
  simp [degree, natDegree_pow]

theorem eval_polynomial (w : ℂ) :
    h.polynomial.eval w = ∏ z ∈ h.zeros, (w - z) ^ analyticOrderNatAt f z := by
  simp [polynomial, eval_prod]

theorem eval_polynomial_eq_zero {w : ℂ} : h.polynomial.eval w = 0 ↔ w ∈ h.zeros := by
  rw [h.eval_polynomial, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨z,hz,he⟩
    have : w = z := sub_eq_zero.mp (of_not_not fun hn ↦ pow_ne_zero _ hn he)
    exact this.symm ▸ hz
  · exact fun hw ↦ ⟨w, hw, by rw [sub_self, zero_pow (h.order_pos hw).ne']⟩

theorem eval_polynomial_boundary (w : ℂ) (hw : w ∈ sphere c r) :
    h.polynomial.eval w ≠ 0 :=
  fun he ↦ h.boundary w hw (h.mem_zeros.mp (h.eval_polynomial_eq_zero.mp he)).2

theorem polynomial_eq_pow (hi : ∀ z ∈ h.zeros, z = c) :
    h.polynomial = (X - C c) ^ h.degree := by
  rw [polynomial, degree, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun z hz ↦ by rw [hi z hz]

theorem degree_eq_order (hi : ∀ z ∈ h.zeros, z = c) :
    h.degree = analyticOrderNatAt f c := by
  unfold degree
  apply Finset.sum_eq_single c
  · exact fun z hz hn ↦ (hn (hi z hz)).elim
  · intro hn
    have hf : f c ≠ 0 := fun he ↦ hn (h.mem_zeros.mpr ⟨mem_closedBall_self h.pos.le,he⟩)
    rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hf)]
    rfl

/-- Enumerate each root as many times as its order. -/
abbrev RootIndex := Σ z : ↥h.zeros, Fin (analyticOrderNatAt f z)

def root (i : h.RootIndex) : ℂ := i.1.val

def rootMultiset : Multiset ℂ := Finset.univ.val.map h.root

theorem card_rootMultiset : h.rootMultiset.card = h.degree := by
  simp only [rootMultiset, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_sigma, Fintype.card_fin]
  exact Finset.sum_attach _ (analyticOrderNatAt f)

theorem prod_rootMultiset :
    (h.rootMultiset.map fun z ↦ X - C z).prod = h.polynomial := by
  unfold rootMultiset
  rw [Multiset.map_map]
  change (∏ i : h.RootIndex, (X - C (h.root i))) = _
  rw [Fintype.prod_sigma]
  simp only [root, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.prod_attach _ (fun z ↦ (X - C z) ^ analyticOrderNatAt f z)

theorem coeff_polynomial {k : ℕ} (hk : k ≤ h.degree) :
    h.polynomial.coeff k = (-1) ^ (h.degree - k) * h.rootMultiset.esymm (h.degree - k) := by
  rw [← h.prod_rootMultiset, ← h.card_rootMultiset]
  exact h.rootMultiset.prod_X_sub_C_coeff (h.card_rootMultiset.symm ▸ hk)

theorem trace_pow (k : ℕ) :
    discTrace f (fun z ↦ z ^ k) c r = ∑ i : h.RootIndex, h.root i ^ k := by
  rw [h.trace_eq_sum (g := fun z ↦ z ^ k) (fun _ _ ↦ analyticAt_id.pow _), Fintype.sum_sigma]
  simp only [root, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  exact (Finset.sum_attach _ (fun z ↦ (analyticOrderNatAt f z : ℂ) * z ^ k)).symm

end ComplexGeometry.IsWeierstrassDisc
