module

public import ComplexGeometry.Topology.Lattice.LatticeCoordinates
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.UpperDiagonal
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Full lattices on real levels of the upper half-plane
-/

public section

open Function Set

namespace ComplexGeometry

theorem exists_real_period {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Submodule ℤ (ℝ × V)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v : L, v.val.1 ≠ 0 := by
  by_contra! h
  let p := LinearMap.fst ℝ ℝ V
  have he : Submodule.span ℝ (L : Set (ℝ × V)) ≤ LinearMap.ker p :=
    Submodule.span_le.mpr fun x hx ↦ h ⟨x, hx⟩
  rw [IsZLattice.span_top (K := ℝ) (L := L)] at he
  exact one_ne_zero (show (1 : ℝ) = 0 from he (show ((1 : ℝ), (0 : V)) ∈ (⊤ : Submodule ℝ (ℝ × V)) from trivial))

theorem normalizes_of_equivariant {G A : Type*} [Group G] (L : Subgroup G)
    (p : A → G) (he : range p = L) (g : G) (T : A → A) (hs : Surjective T)
    (h : ∀ a, g * p a = p (T a) * g) :
    g ∈ Subgroup.normalizer (L : Set G) := by
  rw [Subgroup.mem_normalizer_iff_conj_image_eq, ← he, ← range_comp]
  have hk : MulAut.conj g ∘ p = p ∘ T := by
    funext a
    rw [comp_apply, MulAut.conj_apply, h, mul_inv_cancel_right]
    rfl
  rw [hk, hs.range_comp]

end ComplexGeometry
