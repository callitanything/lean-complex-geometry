/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Sphere/HomotopyGroup.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Skeleton
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.Punctured.StarConvex
public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homotopy groups of spheres up to their dimension

The unit sphere `Sⁿ` of an `(n + 1)`-dimensional real normed space is `(n - 1)`-connected:
`πₖ(Sⁿ, x)` is trivial for every `k < n`, in every degree including `π₀`
(`TauCeti.subsingleton_homotopyGroup_sphere_of_lt`), so its Moore loop space is
`(n - 2)`-connected (`TauCeti.subsingleton_homotopyGroup_mooreLoopSpace_sphere`), and for `n ≥ 2`
its fixed-interval loop space is path connected (`TauCeti.pathConnectedSpace_loopSpace_sphere`).
From this connectivity, by the Hurewicz theorem and the homology of spheres,
`πₙ(Sⁿ, x) ≅ ℤ` for `n ≥ 2` (`TauCeti.homotopyGroupSphereAddEquiv`),
the double Moore loop space of `S³` has first integral homology `ℤ`
(`TauCeti.MooreLoopSpace.doubleFirstHomologySphereAddEquiv`), and for `m ≥ 4` the double Moore loop
space of `Sᵐ` has integral homology `ℤ` in degree `m - 2`
(`TauCeti.MooreLoopSpace.doubleHomologySphereAddEquiv`). In particular `πₙ(Sⁿ, x)` is nontrivial
for `n ≥ 2` (`TauCeti.nontrivial_homotopyGroup_sphere`). In degree zero, as `π₂(S²) ≅ ℤ`,
the double Moore loop space of `S²`
has one path component for each integer, and its reduced zeroth homology is the coproduct of copies
of the coefficients indexed by the nonzero integers
(`TauCeti.MooreLoopSpace.doubleReducedHomology₀SphereIso`); with coefficients in a ring `R` it
contains a copy of `R`, so an infinite cyclic subgroup for `R = ℤ`
(`TauCeti.MooreLoopSpace.exists_injective_doubleReducedHomology₀_sphere`).

The full homology of the loop space of `Sⁿ` is computed downstream, in
`TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic`
(`TauCeti.isZero_singularHomology_mooreLoopSpace_sphere`).

The vanishing follows from cellular compression, as in Hatcher's Corollary 4.12. The sphere
`Sⁿ` has a CW structure with one `0`-cell and one `n`-cell (`TauCeti.sphereCWComplex`), so its
`(n - 1)`-skeleton is a single point. The inclusion of that skeleton is surjective on `πₖ` for
`k ≤ n - 1` (`TauCeti.surjective_homotopyGroupMap_skeletonLT`), so `πₖ(Sⁿ)` is trivial at the
`0`-cell, and hence at every base point since `Sⁿ` is path connected. Spheres of normed spaces are
reduced to Euclidean ones through `TauCeti.sphereHomeomorphOfFinrankEq`. A punctured space
`E ∖ {y}` is homotopy equivalent to the unit sphere, so it is `(n - 1)`-connected as well
(`TauCeti.subsingleton_homotopyGroup_compl_singleton_of_lt`).

In particular the unit sphere `S^{4k-1}` of the quaternionic coordinate space `ℍᵏ` is
`(4k - 2)`-connected (`TauCeti.subsingleton_homotopyGroup_sphere_piLp_quaternion`), and the unit
quaternions `S³` are `2`-connected (`TauCeti.subsingleton_homotopyGroup_sphere_quaternion`).

The isomorphism `πₙ(Sⁿ, x) ≅ ℤ` is the cubical Hurewicz isomorphism
`HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv` followed by the identification
`TauCeti.reducedSingularHomologySphereIso` of `Hₙ(Sⁿ; ℤ)` with `ℤ` determined by an orthonormal
basis, so its sign depends on the orientation of that basis.

## Main declarations

* `TauCeti.subsingleton_homotopyGroup_sphere_of_lt`: `πₖ(Sⁿ, x)` is trivial for `k < n`.
* `TauCeti.subsingleton_homotopyGroup_compl_singleton_of_lt`: `πₖ(E ∖ {y}, x)` is trivial for
  `k < n`, for an `(n + 1)`-dimensional real normed space `E`.
* `TauCeti.subsingleton_homotopyGroup_mooreLoopSpace_sphere`: `πₖ(ΩSⁿ)` is trivial for
  `k + 1 < n`.
* `TauCeti.pathConnectedSpace_loopSpace_sphere`: `ΩSⁿ` is path connected for `n ≥ 2`.
* `TauCeti.subsingleton_homotopyGroup_sphere_piLp_quaternion`: `πₖ(S^{4m-1}, x)` is trivial for
  `k < 4m - 1`, for the unit sphere of `ℍᵐ`.
* `TauCeti.subsingleton_homotopyGroup_sphere_quaternion`: `πₖ(S³, x)` is trivial for `k < 3`.
* `TauCeti.homotopyGroupSphereAddEquiv`: `πₙ(Sⁿ, x) ≅ ℤ` for `n ≥ 2`, given an orthonormal basis.
* `TauCeti.homotopyGroupSphereQuaternionMulEquiv`: `π₃(S³, x) ≅ ℤ` for the unit quaternions.
* `TauCeti.homotopyGroupSphereAddEquivOfFinrankEq`: `πₙ(Sⁿ, x) ≅ ℤ` for `n ≥ 2`, for the unit
  sphere of any `(n + 1)`-dimensional real normed space.
* `TauCeti.MooreLoopSpace.doubleFirstHomologySphereAddEquiv`: `H₁(ΩᴹΩᴹS³; ℤ) ≅ ℤ`.
* `TauCeti.MooreLoopSpace.doubleHomologySphereAddEquiv`: `Hₘ₋₂(ΩᴹΩᴹSᵐ; ℤ) ≅ ℤ` for `m ≥ 4`.
* `TauCeti.MooreLoopSpace.doubleReducedHomology₀SphereIso`: `H~₀(ΩᴹΩᴹS²; R) ≅ ∐_{k ≠ 0} R`,
  with generator `[γ] - [1]` at the integer class of `γ`
  (`TauCeti.MooreLoopSpace.ι_doubleReducedHomology₀SphereIso_inv_ι`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollaries 4.9 and 4.12, and Section 4.2, Corollary 4.25.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Propositions 5.11 and 6.21.
-/

public section

noncomputable section

open Metric Set Module CategoryTheory Limits Topology.RelCWComplex
open scoped Topology Topology.Homotopy

namespace TauCeti

/-- **Spheres are `(n - 1)`-connected** (Hatcher, Corollary 4.9). For the unit sphere `Sⁿ` of an
`(n + 1)`-dimensional real normed space, the homotopy set `πₖ(Sⁿ, x)` is trivial for every
`k = Nat.card N < n`. In degree zero this says that `Sⁿ` is path connected for `n ≥ 1`. For an
infinite index set `N` the cardinality `Nat.card N` is `0` and the homotopy set is trivial, as it
is for every space (`HomotopyGroup.subsingleton_of_infinite`). -/
theorem subsingleton_homotopyGroup_sphere_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {N : Type*} (hN : Nat.card N < n) (x : sphere (0 : E) 1) :
    Subsingleton (HomotopyGroup N (sphere (0 : E) 1) x) := by
  by_cases hfin : Finite N
  swap
  · -- for an infinite index set every homotopy set is trivial
    have := not_finite_iff_infinite.1 hfin
    infer_instance
  have := Fintype.ofFinite N
  have := Module.finite_of_finrank_eq_succ hE
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  let F := EuclideanSpace ℝ (Fin (m + 2))
  have hF : Fintype.card (Fin (m + 2)) = m + 1 + 1 := Fintype.card_fin _
  let _ := sphereCWComplex hF
  -- The `m`-skeleton of the CW structure on `Sᵐ⁺¹` is its pole, the unique `0`-cell.
  have hA := skeletonLT_sphereCWComplex hF (k := m + 1) (by simp) le_rfl
  have hp : spherePole hF ∈ (skeletonLT (sphere (0 : F) 1) (m + 1) : Set F) :=
    hA ▸ mem_singleton _
  have : Subsingleton (skeletonLT (sphere (0 : F) 1) (m + 1)) :=
    (hA ▸ subsingleton_singleton : Set.Subsingleton _).coe_sort
  -- Every class at the `0`-cell comes from the `m`-skeleton (Hatcher, Corollary 4.12); move the
  -- base point along a path in the sphere, and pass from `F` to `E`.
  have hpole := (surjective_homotopyGroupMap_skeletonLT (N := N) (by omega) rfl
    (skeletonLT (sphere (0 : F) 1) _).subset_complex ⟨_, hp⟩).subsingleton
  have : PathConnectedSpace (sphere (0 : F) 1) := isPathConnected_iff_pathConnectedSpace.1 <|
    isPathConnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_cast; omega)
      0 zero_le_one
  let h := sphereHomeomorphOfFinrankEq (hE.trans (finrank_euclideanSpace_fin (n := m + 2)).symm :
    finrank ℝ E = finrank ℝ F)
  exact (HomotopyGroup.homeomorphEquiv (N := N) h x).subsingleton_congr.mpr
    (subsingleton_homotopyGroup_of_pathConnectedSpace hpole)

section Hurewicz

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

end Hurewicz

section Quaternion

open scoped ENNReal Quaternion

end Quaternion

end TauCeti
