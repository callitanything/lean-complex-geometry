module

import ComplexGeometry.Manifold.Meromorphic.LocalAlgebra
public import Mathlib.Algebra.Polynomial.Lifts
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Manifold.Meromorphic.SheetGerm

/-!
# Symmetric polynomials in the germs on the sheets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open Polynomial

variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ,E) ∞ N] {p : M → N}
  {d : ℕ}
  (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (u : meromorphicFunctions E M)
  (e : ∀ z, Fin d ≃ {x : M // p x = z})

/-- Start with a polynomial with coefficients in the full product of
the fields of germs. The enumeration may vary arbitrarily with the point. -/
def sheetPolynomialFamily : Polynomial (∀ z : N, meromorphicGerms E z) :=
  ∏ i, (X - C (fun z ↦ sheetGerm hp u (e z i)))

omit [IsManifold 𝓘(ℂ,E) ∞ N] in
theorem map_sheetPolynomialFamily (y : N) :
    (sheetPolynomialFamily hp u e).map (Pi.evalRingHom (meromorphicGerms E) y) =
      ∏ i, (X - C (sheetGerm hp u (e y i))) := by
  simp only [sheetPolynomialFamily, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    Pi.evalRingHom_apply]

omit [IsManifold 𝓘(ℂ,E) ∞ N] in
theorem sheetPolynomialFamily_eq (e' : ∀ z, Fin d ≃ {x : M // p x = z}) :
    sheetPolynomialFamily hp u e = sheetPolynomialFamily hp u e' := by
  ext n y
  let r := Pi.evalRingHom (meromorphicGerms E) y
  change r ((sheetPolynomialFamily hp u e).coeff n) = r ((sheetPolynomialFamily hp u e').coeff n)
  rw [← coeff_map, ← coeff_map]
  congr 1
  dsimp only [r]
  rw [map_sheetPolynomialFamily, map_sheetPolynomialFamily]
  let τ := (e y).trans (e' y).symm
  rw [← Equiv.prod_comp τ (fun i ↦ X - C (sheetGerm hp u (e' y i)))]
  simp only [τ, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem coeff_sheetPolynomialFamily_mem (hs : HasLocalSheets E p d) (n : ℕ) :
    (sheetPolynomialFamily hp u e).coeff n ∈ meromorphicFunctions E N := by
  intro y
  obtain ⟨e', he'⟩ := exists_representedNear_sheetGerm hp hs u y
  rw [sheetPolynomialFamily_eq hp u e e']
  let r := (representedNear E y).val.toRingHom
  have hl : sheetPolynomialFamily hp u e' ∈ lifts r := by
    apply (mem_lifts _).mpr
    refine ⟨∏ i, (X - C (⟨_, he' i⟩ : representedNear E y)), ?_⟩
    simp only [sheetPolynomialFamily, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    rfl
  obtain ⟨v, hv⟩ := (lifts_iff_coeff_lifts _).mp hl n
  rw [← hv]
  exact v.property

end ComplexGeometry.meromorphicFunctions
