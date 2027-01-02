module

import ComplexGeometry.Manifold.Meromorphic.SymmetricGerms
public import ComplexGeometry.Manifold.Meromorphic.Pullback
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Manifold.Meromorphic.SheetGerm
import ComplexGeometry.Manifold.Meromorphic.Field

/-!
# A monic polynomial for the germs above a finite cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.meromorphicFunctions

open Polynomial

variable {E : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ,E) ∞ N] {p : M → N}
  {d : ℕ}
  [Nonempty N] (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
  (hs : HasLocalSheets E p d) (u : meromorphicFunctions E M)

include hp hs in
/-- The polynomial over the meromorphic functions on the base factors over
every local fraction field according to the sheets, even at poles. -/
theorem exists_sheetPolynomial :
    ∃ P : Polynomial (meromorphicFunctions E N), P.Monic ∧ P.natDegree = d ∧
      ∀ y : N, P.map (germ E y).toRingHom =
        ∏ i, (X - C (sheetGerm hp u (hs.sheets y i))) := by
  have ht : Nontrivial (∀ z : N, meromorphicGerms E z) := by
    obtain ⟨y⟩ := ‹Nonempty N›
    exact ⟨0, 1, fun h ↦ (zero_ne_one : (0 : meromorphicGerms E y) ≠ 1) (congrFun h y)⟩
  let r := (meromorphicFunctions E N).val.toRingHom
  let Q := sheetPolynomialFamily hp u hs.sheets
  have hl : Q ∈ lifts r := by
    refine (lifts_iff_coeff_lifts _).mpr fun n ↦ ?_
    exact ⟨⟨_, coeff_sheetPolynomialFamily_mem hp u hs.sheets hs n⟩, rfl⟩
  have hm : Q.Monic := monic_prod_X_sub_C _ _
  obtain ⟨P,hP,hdeg,hmon⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨P, hmon, hdeg.trans ?_, fun y ↦ ?_⟩
  · unfold Q sheetPolynomialFamily
    rw [natDegree_prod_of_monic (h := fun i _ ↦ monic_X_sub_C _)]
    simp
  · change P.map ((Pi.evalRingHom (meromorphicGerms E) y).comp r) = _
    rw [← Polynomial.map_map, hP]
    exact map_sheetPolynomialFamily hp u hs.sheets y

include hp hs in
/-- Evaluating after pullback gives zero. It suffices to test the evaluation
in the fraction field at one point of the connected covering space. -/
theorem exists_monic_eval₂_pullback [ConnectedSpace M] (h : Surjective p) :
    ∃ P : Polynomial (meromorphicFunctions E N), P.Monic ∧ P.natDegree = d ∧
      P.eval₂ (pullback hp.contMDiff h).toRingHom u = 0 := by
  classical
  obtain ⟨P,hm,hd,hP⟩ := exists_sheetPolynomial hp hs u
  refine ⟨P, hm, hd, ?_⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let r := (germ E x).toRingHom
  let s := (meromorphicGerms.pullbackEquiv (hp x)).toRingEquiv.toRingHom
  have hcomp : r.comp (pullback hp.contMDiff h).toRingHom =
      s.comp (germ E (p x)).toRingHom := by
    apply RingHom.ext
    intro v
    exact (meromorphicGerms.pullbackEquiv_eq_of_isPullback (hp x)
      (isPullback_pullback hp.contMDiff h v)).symm
  apply (show Injective r from injective_germ x)
  rw [hom_eval₂, map_zero, hcomp, eval₂_eq_eval_map, ← Polynomial.map_map, hP,
    Polynomial.map_prod, eval_prod]
  obtain ⟨i,hi⟩ := (hs.sheets (p x)).surjective ⟨x,rfl⟩
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, hi]
  exact sub_eq_zero.mpr (pullbackEquiv_sheetGerm hp u x).symm

end ComplexGeometry.meromorphicFunctions
