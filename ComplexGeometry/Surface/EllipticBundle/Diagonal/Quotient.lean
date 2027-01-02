module

import ComplexGeometry.Torus.Quotient
public import ComplexGeometry.Algebra.Lattice.Complex.ProductLattice
import ComplexGeometry.Algebra.Lattice.Rotation.EllipticRotation
import ComplexGeometry.Analysis.Jacobian.TriangularJacobian
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Torus.TranslationProjection
import ComplexGeometry.Surface.TorusCover.TorusCoverOrder

/-!
# Explicit cyclic quotients of products of elliptic curves

Translate the first coordinate by the reciprocal of the group order and
rotate the second by a lattice-preserving root of unity. Translation
makes the action free. Rotation controls the canonical order.
-/

@[expose] public noncomputable section

open Module Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

/-- The affine lift of a generator of a cyclic action on a product torus. -/
def ellipticGenerator (n : ℕ) (ζ : ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.1 + 1 / n, ζ * x.2)

theorem ellipticGenerator_iterate (n : ℕ) (ζ : ℂ) (k : ℕ) (x : ℂ × ℂ) :
    (ellipticGenerator n ζ)^[k] x = (x.1 + (k : ℂ) / n, ζ ^ k * x.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    simp only [ellipticGenerator, Nat.cast_succ, add_div, add_assoc, pow_succ', mul_assoc]

theorem jacobian_ellipticGenerator (n : ℕ) (ζ : ℂ) (x : ℂ × ℂ) :
    jacobian (ellipticGenerator n ζ) x = ζ := by
  unfold ellipticGenerator
  simpa only [one_mul, add_zero] using
    jacobian_triangular 1 (1 / n) ζ (z := x) (g := fun _ ↦ 0) (differentiableAt_const _)

theorem ellipticGenerator_period (L : Submodule ℤ ℂ) {n : ℕ} (hn : 0 < n) {ζ : ℂ}
    (hz : ζ ^ n = 1) (k : ℕ) (x : ℂ × ℂ) :
    (ellipticGenerator n ζ)^[k] x - x ∈ squareLattice.prod L ↔ n ∣ k := by
  rw [ellipticGenerator_iterate, Submodule.mem_prod]
  simp only [Prod.fst_sub, Prod.snd_sub, add_sub_cancel_left, div_mem_squareLattice_iff hn]
  refine ⟨And.left, fun hk ↦ ⟨hk, ?_⟩⟩
  obtain ⟨m, rfl⟩ := hk
  simp [pow_mul, hz]

theorem ellipticGenerator_respects_lattice (L : Submodule ℤ ℂ) (n : ℕ) {ζ : ℂ}
    (hl : ∀ w ∈ L, ζ * w ∈ L) (x y : ℂ × ℂ) (h : x - y ∈ squareLattice.prod L) :
    ellipticGenerator n ζ x - ellipticGenerator n ζ y ∈ squareLattice.prod L := by
  simp only [ellipticGenerator, Submodule.mem_prod, Prod.fst_sub, Prod.snd_sub,
    add_sub_add_right_eq_sub, ← mul_sub] at *
  exact ⟨h.1, hl _ h.2⟩

/-- A free quotient of the product torus. The period of the translation
can be any positive multiple of the order of the rotation. -/
theorem exists_elliptic_cyclic_quotient (L : Submodule ℤ ℂ) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hz : ζ ^ n = 1)
    (hl : ∀ w ∈ L, ζ * w ∈ L) :
    let P := squareLattice.prod L
    let _ := discrete_product_lattice squareLattice L
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
      (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y) (π : AddAction.orbitRel.Quotient P (ℂ × ℂ) → Y),
      T2Space Y ∧ HasTorusCover (ℂ × ℂ) Y ∧ IsCoveringMap π ∧ Surjective π ∧
        IsLocalDiffeomorph 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) ∞ π ∧
        (∀ x y, π (translationProjection P x) = π (translationProjection P y) ↔
          ∃ k : ℕ, (x.1 + (k : ℂ) / n, ζ ^ k * x.2) - y ∈ P) ∧
        (∀ y, Nat.card {x // π x = y} = n) ∧
        Nonempty (Multiplicative (ZMod n) ≃* deck π) ∧
        canonicalOrder (ℂ × ℂ) Y = orderOf ζ := by
  let P := squareLattice.prod L
  let : DiscreteTopology P := discrete_product_lattice squareLattice L
  have : IsZLattice ℝ P := isZLattice_prod squareLattice L
  have hf : ContDiff ℂ ∞ (ellipticGenerator n ζ) := by unfold ellipticGenerator; fun_prop
  simpa only [ellipticGenerator_iterate, jacobian_ellipticGenerator] using
    exists_cyclic_quotient_of_lattice_map P (ellipticGenerator_respects_lattice L n hl)
      hf hn (ellipticGenerator_period L hn hz)

/-- Every order allowed by the lattice trace argument occurs for an
actual compact complex surface with an unramified torus cover. -/
theorem exists_surface_of_torus_order_iff (n : ℕ) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (ℂ × ℂ) Y)
        (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ Y),
        T2Space Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧ HasTorusCover (ℂ × ℂ) Y ∧
          canonicalOrder (ℂ × ℂ) Y = n) ↔
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  constructor
  · rintro ⟨Y, _, _, _, _, _, _, ⟨L, _, _, π, hπ, _⟩, rfl⟩
    exact canonicalOrder_of_torus_surface_cover L hπ (by simp [finrank_prod])
  · intro hn
    have hp : 0 < n := by omega
    obtain ⟨ζ, L, _, _, hz, hL⟩ := exists_lattice_of_elliptic_order hn
    obtain ⟨Y, tY, cY, mY, _, hY, ht, _, _, _, _, _, _, he⟩ :=
      exists_elliptic_cyclic_quotient L hp hz.pow_eq_one hL
    exact ⟨Y, tY, cY, mY, hY, ht.compactSpace, ht.connectedSpace, ht, he.trans hz.eq_orderOf.symm⟩

end ComplexGeometry
