/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/SimplicialComplex/Simplex/Ball.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.Analysis.Convex.CoordinateSimplex
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Homeomorph.SetCongr

/-!
# A simplex and its boundary as a ball and its sphere

The weak realization of the standard `n`-simplex is homeomorphic to the Euclidean closed
`n`-ball. The same homeomorphism takes exactly the proper faces to the unit sphere, so it
identifies the pair consisting of a simplex and its boundary with the ball and sphere pair.
This supplies compatible geometric models for combinatorial balls and their boundaries.
The same holds for the sup-norm closed ball used by Mathlib's classical CW complexes.
Dimension zero is included: the simplex and ball are singletons and their boundaries empty.
An injective vertex enumeration gives the same ball model for every closed face of a complex;
its barycentric support detects the open ball and boundary sphere.

Dropping the last barycentric coordinate gives an explicit homeomorphism to the coordinate
simplex. The omitted coordinate is one minus the sum of the others. The subsequent ball
identification uses Mathlib's convex-body gauge rescaling through
`TauCeti.exists_homeomorph_coordinateSimplex`. The first comparison reuses
`realizationTopHomeomorphStdSimplex` and Mathlib's `Convexity.StdSimplex`.

`simplexCoordinateReindex` distinguishes the last retained coordinate, and
`simplexBoundaryCoordinateMap` gives the shared ambient linear coordinates for the solid
and boundary simplex comparisons.

Reference: C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
Chapter 2 (simplices and polyhedra).
-/

public section

noncomputable section

open Set Metric TauCeti

namespace AbstractSimplicialComplex

private def topToCoordinateSimplex (n : ℕ)
    (x : Realization (⊤ : AbstractSimplicialComplex (Fin (n + 1)))) :
    coordinateSimplex (Fin n) := by
  let y : Fin n → ℝ := fun i => x.val i.castSucc
  have hsum : (∑ i, y i) + x.val (Fin.last n) = 1 := by
    have h := Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc] at h
    exact h
  refine ⟨y, (mem_coordinateSimplex _ _).mpr ⟨fun i => Realization.nonneg _ x i.castSucc, ?_⟩⟩
  have := Realization.nonneg _ x (Fin.last n)
  linarith

private theorem topToCoordinateSimplex_apply (n : ℕ)
    (x : Realization (⊤ : AbstractSimplicialComplex (Fin (n + 1)))) (i : Fin n) :
    (topToCoordinateSimplex n x).val i = x.val i.castSucc := (rfl)

private def coordinateSimplexToTop (n : ℕ) (y : coordinateSimplex (Fin n)) :
    Realization (⊤ : AbstractSimplicialComplex (Fin (n + 1))) := by
  have hy := (mem_coordinateSimplex _ _).mp y.property
  let z : Fin (n + 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm
    (Fin.snoc y.val (1 - ∑ i, y.val i))
  refine (realizationTopHomeomorphStdSimplex (ι := Fin (n + 1))).symm ⟨z, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [z] using sub_nonneg.mpr hy.2
    · simpa [z] using hy.1 j
  · simp [z, Finsupp.sum_fintype, Fin.sum_univ_castSucc]

private theorem coordinateSimplexToTop_castSucc (n : ℕ) (y : coordinateSimplex (Fin n))
    (i : Fin n) : (coordinateSimplexToTop n y).val i.castSucc = y.val i := by
  simp [coordinateSimplexToTop, realizationTopHomeomorphStdSimplex_symm_apply_val]

private theorem coordinateSimplexToTop_last (n : ℕ) (y : coordinateSimplex (Fin n)) :
    (coordinateSimplexToTop n y).val (Fin.last n) = 1 - ∑ i, y.val i := by
  simp [coordinateSimplexToTop, realizationTopHomeomorphStdSimplex_symm_apply_val]

/-- Dropping the last barycentric coordinate identifies the weak realization of a standard
`n`-simplex with the full-dimensional coordinate simplex. -/
def realizationTopHomeomorphCoordinateSimplex (n : ℕ) :
    Realization (⊤ : AbstractSimplicialComplex (Fin (n + 1))) ≃ₜ coordinateSimplex (Fin n) := by
  let e : Realization (⊤ : AbstractSimplicialComplex (Fin (n + 1))) ≃
      coordinateSimplex (Fin n) := {
    toFun := topToCoordinateSimplex n
    invFun := coordinateSimplexToTop n
    left_inv x := by
      apply Subtype.ext
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [coordinateSimplexToTop_last]
        have h := Realization.sum_eq_one _ x
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc] at h
        simp only [topToCoordinateSimplex_apply]
        linarith
      · simp only [coordinateSimplexToTop_castSucc, topToCoordinateSimplex_apply]
    right_inv y := by
      apply Subtype.ext
      funext i
      simp only [topToCoordinateSimplex_apply, coordinateSimplexToTop_castSucc] }
  have hc : Continuous e := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i =>
      (continuous_apply i.castSucc).comp (continuous_realization_coe _)
  exact e.toHomeomorphOfContinuousClosed hc hc.isClosedMap

/-- The inverse comparison restores the last coordinate as the missing mass. -/
@[simp]
theorem realizationTopHomeomorphCoordinateSimplex_symm_last (n : ℕ)
    (y : coordinateSimplex (Fin n)) :
    ((realizationTopHomeomorphCoordinateSimplex n).symm y).val (Fin.last n) =
      1 - ∑ i, y.val i :=
  coordinateSimplexToTop_last n y

/-- The inverse comparison preserves the retained coordinates. -/
@[simp]
theorem realizationTopHomeomorphCoordinateSimplex_symm_castSucc (n : ℕ)
    (y : coordinateSimplex (Fin n)) (i : Fin n) :
    ((realizationTopHomeomorphCoordinateSimplex n).symm y).val i.castSucc = y.val i :=
  coordinateSimplexToTop_castSucc n y i

section EnumeratedFace

attribute [local instance] Classical.propDecidable

variable {ι : Type*} [DecidableEq ι] (K : AbstractSimplicialComplex ι) {n : ℕ}
  (f : Fin (n + 1) ↪ ι) (hf : Finset.univ.image f ∈ K)

end EnumeratedFace

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

open AbstractSimplicialComplex

variable {ι : Type*} {A : AbstractSimplicialComplex ι} {n : ℕ}

end PreAbstractSimplicialComplex
