module

public import ComplexGeometry.Manifold.Canonical.Descent.StandardVolume
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Liouville
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import ComplexGeometry.Manifold.Canonical.Ring.Order
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import ComplexGeometry.Manifold.Canonical.Section.PowerDescent
import ComplexGeometry.Manifold.Quotient.DeckDescent
public import ComplexGeometry.Manifold.Canonical.Cover.Unramified

/-!
# Canonical order from unimodular transformations of a vector space
-/

public section

open Function
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
  [CompactSpace Y] [ConnectedSpace Y]

theorem canonicalOrder_eq_of_jacobian_powers {p : E → Y}
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p) (hs : Surjective p)
    {G : Type*} (A : G → E → E) (ha : ∀ g, ContDiff ℂ ∞ (A g))
    (hpa : ∀ g, p ∘ A g = p) (ht : ∀ x y, p x = p y → ∃ g, A g x = y)
    {n : ℕ} (hn : 0 < n) (hj : ∀ g x, jacobian (A g) x ^ n = 1)
    (hprim : ∃ g x, IsPrimitiveRoot (jacobian (A g) x) n) :
    canonicalOrder E Y = n := by
  have hmodel : (1 : E → ℂ) ∈ canonicalPower E E (n : ℤ) :=
    mem_canonicalPower_model_iff.mpr contDiff_const
  have hinv : ∀ g, powerPullback E (A g) (n : ℤ) 1 = 1 := by
    intro g
    funext x
    simp [powerPullback_model_apply, zpow_natCast, hj]
  obtain ⟨w, ⟨hw, hwp⟩, _⟩ := (exists_power_descent_iff_invariant hp hs A
    (fun g => contMDiff_iff_contDiff.mpr (ha g)) hpa ht hmodel).mpr hinv
  have hw0 : ∀ y, w y ≠ 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    intro hz
    have he := congrFun hwp x
    simp [powerPullback, hz] at he
  have htdeg : (n : ℤ) ∈ trivialDegrees E Y := mem_trivialDegrees_iff.mpr ⟨w, hw, hw0⟩
  have hdiv : canonicalOrder E Y ∣ n := by
    exact_mod_cast (mem_trivialDegrees_iff_order_dvd E Y _).mp htdeg
  let d := canonicalOrder E Y
  have hddeg : (d : ℤ) ∈ trivialDegrees E Y :=
    (mem_trivialDegrees_iff_order_dvd E Y _).mpr (dvd_refl _)
  obtain ⟨u, hu, hu0⟩ := mem_trivialDegrees_iff.mp hddeg
  let U : E → ℂ := powerPullback E p (d : ℤ) u
  have hU : U ∈ canonicalPower E E (d : ℤ) := powerPullback_mem hp hu
  have hUnz (x : E) : U x ≠ 0 := by
    exact mul_ne_zero (zpow_ne_zero _ (mapJacobian_ne_zero (hp x)
      (mem_chart_source E x) (mem_chart_source E (p x)))) (hu0 (p x))
  have hun : u ^ n ∈ canonicalPower E Y ((n : ℤ) * d) := by
    have hh := pow_mem_canonicalPower hu n
    simpa [mul_comm] using hh
  have hwd : w ^ d ∈ canonicalPower E Y ((n : ℤ) * d) := pow_mem_canonicalPower hw d
  obtain ⟨q, hq⟩ := proportional_to_frame hun hwd (fun y => pow_ne_zero _ (hw0 y))
  have hpow (x : E) : U x ^ n = q := by
    have hh := congrFun hq (p x)
    have hww := congrFun hwp x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply] at hh
    simp only [powerPullback, Pi.one_apply, zpow_natCast] at hww
    dsimp [U, powerPullback]
    rw [zpow_natCast, mul_pow, ← pow_mul, Nat.mul_comm d n, pow_mul]
    calc
      _ = q * (mapJacobian E p x (p x) x ^ n * w (p x)) ^ d := by
        rw [← hh, mul_pow]
        ring
      _ = q := by rw [hww]; simp
  have hb : Bornology.IsBounded (Set.range U) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max 1 ‖q‖, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : ‖U x‖ ≤ 1
    · exact hx.trans (le_max_left _ _)
    · have hx' : 1 ≤ ‖U x‖ := le_of_not_ge hx
      have hh := le_self_pow₀ hx' hn.ne'
      rw [← norm_pow, hpow] at hh
      exact hh.trans (le_max_right _ _)
  have hUconst (x y : E) : U x = U y :=
    ((mem_canonicalPower_model_iff.mp hU).differentiable (by simp)).apply_eq_apply_of_bounded hb x y
  obtain ⟨g, x, hprim⟩ := hprim
  have hfix : powerPullback E (A g) (d : ℤ) U = U := by
    dsimp [U]
    rw [← powerPullback_comp (contMDiff_iff_contDiff.mpr (ha g)) hp.contMDiff, hpa g]
  have hfixed := congrFun hfix x
  rw [powerPullback_model_apply, hUconst (A g x) x] at hfixed
  have hroot : jacobian (A g) x ^ d = 1 := by
    have hh : jacobian (A g) x ^ (d : ℤ) * U x = 1 * U x := by
      simpa using hfixed
    have he := mul_right_cancel₀ (hUnz x) hh
    simpa [zpow_natCast] using he
  have hdiv' : n ∣ d := (hprim.pow_eq_one_iff_dvd d).mp hroot
  exact Nat.dvd_antisymm hdiv hdiv'

end ComplexGeometry
