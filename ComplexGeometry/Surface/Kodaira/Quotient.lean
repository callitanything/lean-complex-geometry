module

import ComplexGeometry.Algebra.Lattice.Rotation.IntegralRotation
import ComplexGeometry.Algebra.Lattice.Shear.ShearPeriod
import ComplexGeometry.Manifold.Canonical.Descent.CyclicVolume
public import ComplexGeometry.Surface.Kodaira.Shear.ShearQuotient
import ComplexGeometry.Surface.Kodaira.SecondaryKodaira
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.Kodaira.Tower
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ComplexGeometry.Analysis.Jacobian.TriangularJacobian
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.Kodaira.Primary.PrimaryDescent
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Secondary Kodaira surfaces of every possible canonical order

The base and fiber periods are taken from the same quadratic ring.
A horizontal rotation preserves the shear while the carefully chosen
vertical translation rules out fixed points even over fixed base points.
-/

@[expose] public noncomputable section

open Function Module
open scoped Manifold ContDiff ComplexConjugate

namespace ComplexGeometry

/-- An affine lift to the universal covering plane. -/
def kodairaGenerator (n : ℕ) (ζ : ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (ζ * x.1, x.2 + 1 / n)

theorem kodairaGenerator_iterate (n : ℕ) (ζ : ℂ) (k : ℕ) (x : ℂ × ℂ) :
    (kodairaGenerator n ζ)^[k] x = (ζ ^ k * x.1, x.2 + (k : ℂ) / n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    simp only [kodairaGenerator, Nat.cast_succ, add_div, add_assoc, pow_succ', mul_assoc]

theorem jacobian_kodairaGenerator (n : ℕ) (ζ : ℂ) (x : ℂ × ℂ) :
    jacobian (kodairaGenerator n ζ) x = ζ := by
  unfold kodairaGenerator
  simpa only [mul_one, one_mul, add_zero] using
    jacobian_triangular ζ 0 1 (z := x) (g := fun _ ↦ 1 / n) (differentiableAt_const _)

def integralShear (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hm : ∀ u ∈ L, ∀ v ∈ L, u * v ∈ L) (hc : ∀ u ∈ L, conj u ∈ L)
    (n : ℕ) : ShearPeriods where
  base := L
  fiber := L
  slope := (n : ℂ) • Complex.conjCLE.toContinuousLinearMap
  integral u hu v hv := by
    change (n : ℂ) * conj u * v ∈ L
    rw [mul_assoc, ← nsmul_eq_mul]
    exact L.nsmul_mem (hm _ (hc u hu) v hv) n

namespace integralShear

variable (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
  (hm : ∀ u ∈ L, ∀ v ∈ L, u * v ∈ L) (hc : ∀ u ∈ L, conj u ∈ L)
  {n : ℕ} {ζ : ℂ}

theorem primary (h₁ : (1 : ℂ) ∈ L) (hi : ∃ u ∈ L, u.im ≠ 0) (hn : 0 < n) :
    IsPrimaryKodairaSurface (ℂ × ℂ) (integralShear L hm hc n).Surface := by
  obtain ⟨u, hu, him⟩ := hi
  apply (integralShear L hm hc n).primary ⟨u, hu⟩ ⟨1, h₁⟩
  change (n : ℂ) * conj u * 1 ≠ (n : ℂ) * conj 1 * u
  simpa [Nat.ne_of_gt hn, Complex.conj_eq_iff_im] using him

theorem compatible (hn : 0 < n) (hz : IsPrimitiveRoot ζ n) (hζ : ζ ∈ L)
    (x y : ℂ × ℂ) (h : (integralShear L hm hc n).proj x = (integralShear L hm hc n).proj y) :
    (integralShear L hm hc n).proj (kodairaGenerator n ζ x) =
      (integralShear L hm hc n).proj (kodairaGenerator n ζ y) := by
  rw [ShearPeriods.proj_eq_iff] at h ⊢
  have hnorm : ζ * conj ζ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn.ne']
    simp
  simp only [kodairaGenerator, ← mul_sub, add_sub_add_right_eq_sub]
  refine ⟨hm _ hζ _ h.1, ?_⟩
  change x.2 - y.2 - (n : ℂ) * conj (ζ * (x.1 - y.1)) * (ζ * y.1) ∈ L
  rw [map_mul, show (n : ℂ) * (conj ζ * conj (x.1 - y.1)) * (ζ * y.1) =
    ζ * conj ζ * ((n : ℂ) * conj (x.1 - y.1) * y.1) by ring, hnorm, one_mul]
  exact h.2

theorem period (h₁ : (1 : ℂ) ∈ L) (hf : ∀ k : ℕ, (k : ℂ) / n ∈ L ↔ n ∣ k)
    (hz : IsPrimitiveRoot ζ n) (hζ : ζ ∈ L) (k : ℕ) (x : ℂ × ℂ) :
    (integralShear L hm hc n).proj ((kodairaGenerator n ζ)^[k] x) =
      (integralShear L hm hc n).proj x ↔ n ∣ k := by
  rw [kodairaGenerator_iterate, ShearPeriods.proj_eq_iff]
  simp only [add_sub_cancel_left]
  exact shear_rotation_period L h₁ hm hc hf hz hζ k x.1

end integralShear

/-- A primary quotient and a free cyclic action realizing each order in row 6b
of Table 10 of *Compact Complex Surfaces*. -/
theorem exists_kodaira_cyclic_quotient {n : ℕ} (hn : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) :
    ∃ (d : ShearPeriods) (ζ : ℂ) (Y : Type) (_ : TopologicalSpace Y)
      (_ : ChartedSpace (ℂ × ℂ) Y) (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y) (π : d.Surface → Y),
      IsPrimitiveRoot ζ n ∧ IsSecondaryKodairaSurface (ℂ × ℂ) Y ∧
      IsPrimaryKodairaCover (ℂ × ℂ) π ∧ IsCoveringMap π ∧
      (∀ x y, π (d.proj x) = π (d.proj y) ↔
        ∃ k : ℕ, d.proj (ζ ^ k * x.1, x.2 + (k : ℂ) / n) = d.proj y) ∧
      (∀ y, Nat.card {x // π x = y} = n) ∧
      Nonempty (Multiplicative (ZMod n) ≃* deck π) ∧ canonicalOrder (ℂ × ℂ) Y = n := by
  obtain ⟨ζ, L, _, _, hz, hζ, h₁, hi, hm, hc, hf⟩ := exists_integral_rotation hn
  let d := integralShear L hm hc n
  have hp : 0 < n := by omega
  have hX := integralShear.primary L hm hc h₁ hi hp
  have := d.compactSpace
  obtain ⟨w, hw, h₀, hv⟩ := d.volume
  have hg : ContDiff ℂ ∞ (kodairaGenerator n ζ) := by unfold kodairaGenerator; fun_prop
  obtain ⟨Y, t, e, m, π, hT, hK, hC, hs, hcov, hπ, hrel, hdeg, hG, horder⟩ :=
    exists_cyclic_quotient_of_volume_lift d.localDiffeomorph d.quotient.surjective hw h₀ hv hg
      (integralShear.compatible L hm hc hp hz hζ) hp (integralShear.period L hm hc h₁ hf hz hζ)
      (jacobian_kodairaGenerator n ζ)
  have he := horder.trans hz.eq_orderOf.symm
  have hcover : IsPrimaryKodairaCover (ℂ × ℂ) π := ⟨hX, hπ, hs⟩
  have hn' : ¬IsPrimaryKodairaSurface (ℂ × ℂ) Y := by
    intro h
    have ho := h.canonicalOrder_eq_one
    omega
  refine ⟨d, ζ, Y, t, e, m, π, hz, ⟨hcover.surface, hn',
    d.Surface, inferInstance, inferInstance, hX, π, hπ, hs⟩, hcover, hcov, ?_, hdeg, hG, he⟩
  simpa only [kodairaGenerator_iterate] using hrel

theorem exists_secondary_of_order_iff (n : ℕ) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
      (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
      IsSecondaryKodairaSurface (ℂ × ℂ) Y ∧ canonicalOrder (ℂ × ℂ) Y = n) ↔
    n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · rintro ⟨Y, _, _, _, h, rfl⟩
    exact h.canonicalOrder_cases
  · intro hn
    obtain ⟨_, _, Y, t, c, m, _, _, h, _, _, _, _, _, he⟩ := exists_kodaira_cyclic_quotient hn
    exact ⟨Y, t, c, m, h, he⟩

end ComplexGeometry
