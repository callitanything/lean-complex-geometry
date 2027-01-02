module

import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Vieta
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import ComplexGeometry.Manifold.Canonical.Ring.PowerTransfer

/-!
# The norm of a pluricanonical section under a finite unramified cover

The elementary symmetric functions of the inverse-branch pullbacks give
sections downstairs. Labeling the sheets pointwise is harmless since the
polynomial is invariant under permutation. The constant coefficient, up to
sign, is the norm. This construction works in all integer degrees.
-/

public noncomputable section

open Function Polynomial Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A map has d simultaneous holomorphic inverse branches locally at each
point, listing every point in every fiber once. -/
@[expose] def HasLocalSheets (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [ChartedSpace E N] (φ : M → N) (d : ℕ) : Prop :=
  ∀ y : N, ∃ (U : Set N) (σ : Fin d → N → M), IsOpen U ∧ y ∈ U ∧
    (∀ i, IsLocalDiffeomorphOn 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ (σ i) U) ∧
    ∀ z ∈ U, ∃ e : Fin d ≃ {x : M // φ x = z}, ∀ i, (e i).val = σ i z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E M] [ChartedSpace E N] {φ : M → N} {d : ℕ}

namespace HasLocalSheets

variable (h : HasLocalSheets E φ d)

/-- A pointwise enumeration of a fiber. -/
def sheets (y : N) : Fin d ≃ {x : M // φ x = y} :=
  Classical.choice (by
    obtain ⟨U, _, _, hy, _, he⟩ := h y
    exact ⟨(he y hy).choose⟩)

include h in
theorem card_fiber (y : N) : Nat.card {x : M // φ x = y} = d := by
  rw [← Nat.card_congr (h.sheets y), Nat.card_fin]

variable [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ N] {m : ℤ}

/-- Transport a preferred coefficient to the preferred frame downstairs. -/
@[expose] def value (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    (φ : M → N) (m : ℤ) (g : M → ℂ) (x : M) : ℂ :=
  g x / mapJacobian E φ x (φ x) x ^ m

/-- The monic polynomial whose roots are the transported coefficients. -/
def fiberPolynomial (g : canonicalPower E M m) (y : N) : ℂ[X] :=
  ∏ i, (X - C (value E φ m g.val (h.sheets y i).val))

theorem fiberPolynomial_eq (g : canonicalPower E M m) (y : N)
    (e : Fin d ≃ {x : M // φ x = y}) :
    h.fiberPolynomial g y = ∏ i, (X - C (value E φ m g.val (e i).val)) := by
  let τ := (h.sheets y).trans e.symm
  rw [← Equiv.prod_comp τ (fun i ↦ X - C (value E φ m g.val (e i).val))]
  simp [fiberPolynomial, τ]

theorem monic_fiberPolynomial (g : canonicalPower E M m) (y : N) :
    (h.fiberPolynomial g y).Monic :=
  monic_prod_X_sub_C _ _

@[simp]
theorem natDegree_fiberPolynomial (g : canonicalPower E M m) (y : N) :
    (h.fiberPolynomial g y).natDegree = d := by
  simp [fiberPolynomial]

theorem eval_fiberPolynomial (g : canonicalPower E M m) (x : M) :
    (h.fiberPolynomial g (φ x)).eval (value E φ m g.val x) = 0 := by
  obtain ⟨i, hi⟩ := (h.sheets (φ x)).surjective ⟨x, rfl⟩
  rw [fiberPolynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem value_eq_powerPullback (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)
    {σ : N → M} {z : N} (hσ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ σ z)
    (hi : φ ∘ σ =ᶠ[𝓝 z] id) (m : ℤ) (g : M → ℂ) :
    value E φ m g (σ z) = powerPullback E σ m g z := by
  have hc := mapJacobian_comp hσ (hφ (σ z)).contMDiffAt
  have he : φ (σ z) = z := hi.eq_of_nhds
  rw [he] at hc
  have hone := mapJacobian_local_id (E := E) hi
  have hj : mapJacobian E σ z (σ z) z = (mapJacobian E φ (σ z) z (σ z))⁻¹ :=
    eq_inv_of_mul_eq_one_right (hc.symm.trans hone)
  rw [value, powerPullback, he, hj, inv_zpow, div_eq_mul_inv, mul_comm]

variable [FiniteDimensional ℂ E] (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)

include hφ in
/-- Vieta's formula in the local frames gives the coefficient of degree
j as a section of the power m(d-j). -/
theorem coeff_fiberPolynomial_mem (g : canonicalPower E M m) (j : ℕ) :
    (fun y ↦ (h.fiberPolynomial g y).coeff j) ∈
      canonicalPower E N (m * ((d - j : ℕ) : ℤ)) := by
  by_cases hj : j ≤ d
  case neg =>
    have hz (y : N) : (h.fiberPolynomial g y).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_fiberPolynomial]; omega)
    rw [show (fun y ↦ (h.fiberPolynomial g y).coeff j) = 0 from funext hz]
    exact Submodule.zero_mem _
  intro p y hy
  obtain ⟨U, σ, ho, hyU, hs, he⟩ := h y
  let v (i : Fin d) := powerPullback E (σ i) m g.val
  have hp (i : Fin d) := contMDiffOn_powerPullback ho (hs i) g p
  have hv (z : N) (hz : z ∈ U) (i : Fin d) :
      value E φ m g.val (σ i z) = v i z := by
    apply value_eq_powerPullback hφ (hs i ⟨z, hz⟩).contMDiffAt
    filter_upwards [ho.mem_nhds hz] with w hw
    obtain ⟨e, hwe⟩ := he w hw
    exact (show φ (σ i w) = w by rw [← hwe i]; exact (e i).property)
  have hpoly (z : N) (hz : z ∈ U) :
      h.fiberPolynomial g z = ∏ i, (X + C (-(v i z))) := by
    obtain ⟨e, hze⟩ := he z hz
    rw [h.fiberPolynomial_eq g z e]
    simp only [hze, hv z hz, map_neg, sub_eq_add_neg]
  let T := (Finset.univ : Finset (Fin d)).powersetCard (d - j)
  let f (s : Finset (Fin d)) (z : N) := ∏ i ∈ s, -(powerCoeff E m (v i) p z)
  have hf (s : Finset (Fin d)) : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (f s)
      ((chartAt E p).source ∩ U) :=
    contMDiffOn_finsetProd (f := fun i z ↦ -(powerCoeff E m (v i) p z)) fun i _ ↦ (hp i).neg
  have hc := contMDiffOn_finsetSum (t := T) (f := f) (fun s _ ↦ hf s)
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffOn.contMDiffAt
    (hc.congr ?_) (((chartAt E p).open_source.inter ho).mem_nhds ⟨hy, hyU⟩))
  intro z hz
  rw [powerCoeff, hpoly z hz.2, Finset.prod_X_add_C_coeff _ _
    (by simpa using hj), Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hcard := (Finset.mem_powersetCard.mp hs).2
  simp only [f, powerCoeff, ← mul_neg, Finset.prod_mul_distrib, Finset.prod_const,
    hcard, zpow_mul, zpow_natCast]

/-- Product over a fiber in the canonical frame on the base. -/
def normSection (g : canonicalPower E M m) : canonicalPower E N (m * (d : ℤ)) :=
  ⟨fun y ↦ ∏ i, value E φ m g.val (h.sheets y i).val, by
    have hc := h.coeff_fiberPolynomial_mem hφ g 0
    rw [Nat.sub_zero] at hc
    convert (canonicalPower E N (m * (d : ℤ))).smul_mem ((-1 : ℂ) ^ d) hc using 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul, coeff_zero_eq_eval_zero, fiberPolynomial, eval_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub, Finset.prod_neg, Finset.card_univ,
      Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow]⟩

theorem normSection_apply (g : canonicalPower E M m) (y : N) :
    (h.normSection hφ g).val y = ∏ i, value E φ m g.val (h.sheets y i).val := by
  rfl

theorem normSection_ne_zero_iff (g : canonicalPower E M m) (y : N) :
    (h.normSection hφ g).val y ≠ 0 ↔ ∀ x, φ x = y → g.val x ≠ 0 := by
  have hv (x : M) : value E φ m g.val x ≠ 0 ↔ g.val x ≠ 0 := by
    have hj := mapJacobian_ne_zero (hφ x) (mem_chart_source E x) (mem_chart_source E (φ x))
    simp [value, zpow_ne_zero _ hj]
  rw [normSection_apply, Finset.prod_ne_zero_iff]
  constructor
  · intro hne x hx
    obtain ⟨i, hi⟩ := (h.sheets y).surjective ⟨x, hx⟩
    simpa only [hi, hv] using hne i (Finset.mem_univ i)
  · intro hne i _
    exact (hv _).mpr (hne _ (h.sheets y i).property)

include h hφ in
theorem norm_trivialDegrees (hm : m ∈ trivialDegrees E M) :
    m * (d : ℤ) ∈ trivialDegrees E N := by
  obtain ⟨g, hg, hg'⟩ := mem_trivialDegrees_iff.mp hm
  apply mem_trivialDegrees_iff.mpr
  exact ⟨_, (h.normSection hφ ⟨g, hg⟩).property, fun y ↦
    (h.normSection_ne_zero_iff hφ _ y).mpr (fun x _ ↦ hg' x)⟩

include h hφ in
theorem canonicalOrder_dvd_mul : canonicalOrder E N ∣ canonicalOrder E M * d := by
  have hmem : (canonicalOrder E M : ℤ) ∈ trivialDegrees E M :=
    (mem_trivialDegrees_iff_order_dvd E M _).mpr (dvd_refl _)
  exact_mod_cast (mem_trivialDegrees_iff_order_dvd E N _).mp (h.norm_trivialDegrees hφ hmem)

end HasLocalSheets

variable [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, E) ∞ N] [FiniteDimensional ℂ E]
  (hφ : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ φ)

include hφ in
theorem trivialDegrees_le_of_localDiffeomorph :
    trivialDegrees E N ≤ trivialDegrees E M := by
  intro m hm
  obtain ⟨g, hg, hne⟩ := mem_trivialDegrees_iff.mp hm
  refine mem_trivialDegrees_iff.mpr ⟨_, powerPullback_mem hφ hg, fun x ↦ ?_⟩
  exact mul_ne_zero (zpow_ne_zero m
    (mapJacobian_ne_zero (hφ x) (mem_chart_source E x) (mem_chart_source E (φ x)))) (hne _)

include hφ in
theorem canonicalOrder_dvd_of_localDiffeomorph : canonicalOrder E M ∣ canonicalOrder E N := by
  have hmem : (canonicalOrder E N : ℤ) ∈ trivialDegrees E N :=
    (mem_trivialDegrees_iff_order_dvd E N _).mpr (dvd_refl _)
  exact_mod_cast (mem_trivialDegrees_iff_order_dvd E M _).mp
    (trivialDegrees_le_of_localDiffeomorph hφ hmem)

variable [CompactSpace M] [T2Space M] [Nonempty M] [T2Space N] [PreconnectedSpace N]

include hφ in
theorem canonicalOrder_dvd_mul_card_fiber (y : N) :
    canonicalOrder E N ∣ canonicalOrder E M * Nat.card {x : M // φ x = y} := by
  obtain ⟨d, _, h⟩ := exists_finite_local_sheets hφ
  have h' : HasLocalSheets E φ d := h
  rw [h'.card_fiber y]
  exact h'.canonicalOrder_dvd_mul hφ

include hφ in
theorem canonicalOrder_eq_zero_iff_of_compact_localDiffeomorph :
    canonicalOrder E M = 0 ↔ canonicalOrder E N = 0 := by
  obtain ⟨d, hd, h⟩ := exists_finite_local_sheets hφ
  have h' : HasLocalSheets E φ d := h
  constructor
  · intro hz
    simpa only [hz, zero_dvd_iff] using canonicalOrder_dvd_of_localDiffeomorph hφ
  · intro hz
    simpa only [hz, zero_dvd_iff, mul_eq_zero, hd.ne', or_false] using h'.canonicalOrder_dvd_mul hφ

end ComplexGeometry
