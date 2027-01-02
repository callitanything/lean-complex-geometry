module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import ComplexGeometry.Algebra.LinearMap.IntegralLattice
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic

/-!
# Two integral intersection tests for the rank of a pairing
-/

@[expose] public noncomputable section

open Function Module

namespace ComplexGeometry

private theorem finrank_of_test_map {R M N : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (u : M →ₗ[R] N)
    (he : LinearMap.ker u ≤ Submodule.torsion R M) (hu : Surjective u) :
    finrank R M = finrank R N := by
  have h := (u.quotKerEquivOfSurjective hu).finrank_eq
  rwa [finrank_quotient_eq_of_le_torsion he] at h

/-- An isotropic vector and a vector pairing to one with it give integral
coordinates modulo torsion if their common annihilator is in the radical. -/
theorem finrank_eq_two_of_isotropic_pair
    {G : Type*} [AddCommGroup G] [Module ℤ G] [Module.Finite ℤ G]
    {B : LinearMap.BilinForm ℤ G} (hs : B.IsSymm) (hu : Surjective B)
    {f a : G} (hf : B f f = 0) (ha : B f a = 1)
    (hz : ∀ x, B f x = 0 → B a x = 0 → ∀ y, B x y = 0) :
    finrank ℤ G = 2 := by
  let u := (B f).prod (B a)
  have he : LinearMap.ker u ≤ Submodule.torsion ℤ G := by
    rw [← ker_pairing_eq_torsion B hs hu]
    intro x hx
    have h : (B f x, B a x) = ((0 : ℤ), (0 : ℤ)) := LinearMap.mem_ker.mp hx
    exact LinearMap.mem_ker.mpr (LinearMap.ext (hz x (congrArg Prod.fst h) (congrArg Prod.snd h)))
  have hsur : Surjective u := by
    rintro ⟨m,n⟩
    refine ⟨m • a + (n - m * B a a) • f,?_⟩
    apply Prod.ext
    · change B f _ = m
      simp [hf,ha]
    · change B a _ = n
      simp [hs.eq a f,ha]
  rw [finrank_of_test_map u he hsur,finrank_prod,finrank_self]

end ComplexGeometry
