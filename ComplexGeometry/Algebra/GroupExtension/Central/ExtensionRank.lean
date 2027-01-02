module

import ComplexGeometry.Algebra.Character.CharacterExtension
import ComplexGeometry.Algebra.Lattice.Complex.LatticeFunctionals
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import ComplexGeometry.Algebra.Affine.UpperHalfPlane.RealCharacters
public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Real character rank of an extension of two plane lattices
-/

public section

open Function Module

namespace ComplexGeometry

theorem finiteDimensional_realCharacters_elliptic (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    FiniteDimensional ℝ (RealCharacters (Multiplicative L)) :=
  Module.Finite.of_surjective (latticeRestriction L) (latticeRestriction_bijective L).surjective

theorem finrank_realCharacters_elliptic (L : Submodule ℤ ℂ)
    [DiscreteTopology L] [IsZLattice ℝ L] : finrank ℝ (RealCharacters (Multiplicative L)) = 2 := by
  change finrank ℝ (L →+ ℝ) = 2
  rw [← (LinearEquiv.ofBijective _ (latticeRestriction_bijective L)).finrank_eq,
    Subspace.dual_finrank_eq, Complex.finrank_real_complex]

variable {G : Type*} [Group G] {B F : Submodule ℤ ℂ}
  [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ B] [IsZLattice ℝ F]
  (i : Multiplicative F →* G) (p : G →* Multiplicative B)
  (hp : Surjective p) (he : p.ker = i.range)

include hp he in
theorem finiteDimensional_realCharacters_lattice_extension :
    FiniteDimensional ℝ (RealCharacters G) := by
  have := finiteDimensional_realCharacters_elliptic B
  have := finiteDimensional_realCharacters_elliptic F
  have h : Function.Exact (characterPullback p) (characterPullback i).rangeRestrict := by
    apply LinearMap.exact_iff.mpr
    rw [LinearMap.ker_rangeRestrict, characterPullback_range_exact i p hp he]
  have hs : Surjective (characterPullback i).rangeRestrict := by
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  exact Module.Finite.of_exact (R := ℝ) (M := RealCharacters (Multiplicative B))
    (N := RealCharacters G) (P := LinearMap.range (characterPullback i))
    (f := characterPullback p) (g := (characterPullback i).rangeRestrict) h hs

include hp he in
theorem finrank_realCharacters_lattice_extension :
    finrank ℝ (RealCharacters G) =
      finrank ℝ (LinearMap.range (characterPullback i)) + 2 := by
  have := finiteDimensional_realCharacters_lattice_extension i p hp he
  have hi : p.range.FiniteIndex := by
    rw [MonoidHom.range_eq_top.mpr hp]
    infer_instance
  rw [← (characterPullback i).finrank_range_add_finrank_ker,
    ← characterPullback_range_exact i p hp he,
    LinearMap.finrank_range_of_inj (characterPullback_injective_of_finiteIndex p hi),
    finrank_realCharacters_elliptic]

end ComplexGeometry
