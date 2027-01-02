module

public import ComplexGeometry.Algebra.Lattice.Complex.LatticeFunctionals
import ComplexGeometry.Algebra.GroupExtension.Cyclic.CyclicInvariance
public import Mathlib.Analysis.Complex.Basic
public import ComplexGeometry.Algebra.Character.InvariantCharacters

/-!
# Real characters of a cyclic extension of a full lattice

When the conjugation action of a lift of the generator extends linearly
to the ambient vector space, the real characters of the group are the
annihilator of the moved directions.
-/

public section

open Function Module

namespace ComplexGeometry

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Group G] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  (i : Multiplicative L →* G) (hi : Injective i) (a : G)
  (hn : ∀ x, ∃ y, a * i x = i y * a)
  (hg : ∀ g : G, ∃ x n, g = i x * a ^ (n : ℕ))
  (A : E →ₗ[ℂ] E)
  (hA : ∀ x y, a * i x = i y * a → A x.toAdd.val = y.toAdd.val)

include hi hn hg hA in
theorem latticeRestriction_mem_invariantCharacters (f : Module.Dual ℝ E) :
    (show RealCharacters (Multiplicative L) from latticeRestriction L f) ∈ invariantCharacters i ↔
      f ∈ ((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ).dualAnnihilator := by
  have := FiniteDimensional.trans ℝ ℂ E
  rw [mem_invariantCharacters_iff_generator i hi a hn hg, Submodule.mem_dualAnnihilator]
  constructor
  · intro hf
    have he : f.comp (A.restrictScalars ℝ) = f := by
      apply (latticeRestriction_bijective L).injective
      apply AddMonoidHom.ext
      intro x
      obtain ⟨y, hy⟩ := hn (Multiplicative.ofAdd x)
      change f (A x.val) = f x.val
      rw [show A x.val = y.toAdd.val from hA _ _ hy]
      exact (hf _ _ hy).symm
    rintro _ ⟨x, rfl⟩
    change f (A x - x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun he x)
  · intro hf x y hxy
    have he : f (A x.toAdd.val - x.toAdd.val) = 0 := hf _ ⟨x.toAdd.val, rfl⟩
    rw [map_sub, hA _ _ hxy] at he
    exact (sub_eq_zero.mp he).symm

include hi hn hg hA in
theorem nonempty_realCharactersEquiv_annihilator (hf : i.range.FiniteIndex) :
    Nonempty (RealCharacters G ≃ₗ[ℝ]
      ((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ).dualAnnihilator) := by
  have := FiniteDimensional.trans ℝ ℂ E
  let e : Module.Dual ℝ E ≃ₗ[ℝ] RealCharacters (Multiplicative L) :=
    LinearEquiv.ofBijective _ (latticeRestriction_bijective L)
  let V := ((LinearMap.range (A - LinearMap.id)).restrictScalars ℝ).dualAnnihilator
  have he : V.map e.toLinearMap = invariantCharacters i := by
    ext χ
    obtain ⟨f, rfl⟩ := e.surjective χ
    rw [Submodule.mem_map_equiv]
    rw [LinearEquiv.symm_apply_apply]
    exact (latticeRestriction_mem_invariantCharacters L i hi a hn hg A hA f).symm
  exact ⟨(invariantCharactersEquiv i hi hf).trans (e.ofSubmodules _ _ he).symm⟩

end ComplexGeometry
