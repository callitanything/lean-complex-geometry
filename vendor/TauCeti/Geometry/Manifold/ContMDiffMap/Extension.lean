/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ContMDiffMap/Extension.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Extending local smooth data to global smooth maps

Vector-valued data on a closed subset of a smooth manifold extend globally if they
extend smoothly near every point of that subset. The extension can have topological
support inside any prescribed open neighbourhood. This is the partition-of-unity
step in extending velocities from an embedded submanifold to its ambient manifold.

The construction reduces to Mathlib's `exists_contMDiffMap_forall_mem_convex_of_local`, applied
to singleton constraints on the closed set and zero constraints off an open neighbourhood whose
closure lies in the prescribed one.

The pointwise form needs only one bump function: a function that is smooth on a
neighbourhood of a point has the germ there of a globally smooth map
(`ContMDiffOn.exists_contMDiffMap_eventuallyEq`), with no paracompactness assumption.
A smooth map on an open subset, extended arbitrarily outside it, stays smooth on that subset
(`ContMDiffMap.contMDiffOn_extend`), and therefore agrees near any point of the open subset with
the restriction of a global smooth map
(`ContMDiff.exists_contMDiffMap_eventuallyEq_comp_subtype_val`), or of a globally smooth positive
function when it is positive (`ContMDiff.exists_contMDiffMap_pos_eventuallyEq_comp_subtype_val`).
For manifold-valued maps on an open star-convex subset of a finite-dimensional real space,
`ContMDiffOn.exists_contMDiff_eventuallyEq_of_starConvex` gives a global map agreeing near
any set closed in the ambient real space and contained in the domain.
A closed set inside an open set has a smooth `[0, 1]`-valued cutoff equal to one exactly on the
closed set, with topological support in the open set
(`IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff`).
Multiplying by a cutoff with topological support in an open subset `U` turns a smooth map on `U`,
extended by zero, into a smooth map on the whole manifold (`ContMDiffMap.cutoffExtend`).
Reference: M. Hirsch, *Differential Topology*, Chapter 2, §2, and Chapter 8, §1.
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 E E' H H' M M' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M'] {n : ℕ∞ω}

end ContMDiffMap

section Cutoff

variable {𝕜 E E' F H H' M P : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}

/-- A product `ψ • g` is `C^n` on the whole manifold when `ψ` and `g` are `C^n` on an open set `s`
containing the topological support of `ψ`: multiplying by a cutoff `ψ` globalizes a vector-valued
map defined on `s`. -/
theorem ContMDiffOn.contMDiff_smul_of_tsupport_subset {ψ : M → 𝕜} {g : M → F} {s : Set M}
    (hg : ContMDiffOn I 𝓘(𝕜, F) n g s) (hs : IsOpen s)
    (hψ : ContMDiffOn I 𝓘(𝕜) n ψ s) (hψs : tsupport ψ ⊆ s) :
    ContMDiff I 𝓘(𝕜, F) n (fun x ↦ ψ x • g x) := by
  refine contMDiff_of_tsupport fun x hx ↦ ?_
  have hxs : x ∈ s := hψs (tsupport_smul_subset_left ψ g hx)
  exact (hψ.contMDiffAt (hs.mem_nhds hxs)).smul (hg.contMDiffAt (hs.mem_nhds hxs))

namespace ContMDiffMap

variable {U : TopologicalSpace.Opens M} {σ : M → 𝕜}

end ContMDiffMap

end Cutoff

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ∞}

/-- **A smooth germ is the germ of a global smooth map.** A vector-valued function that is `C^n`
on a neighbourhood of a point agrees near that point with a globally `C^n` map, namely its
product with a smooth bump function supported in that neighbourhood. -/
theorem ContMDiffOn.exists_contMDiffMap_eventuallyEq {U : Set M} {g : M → F} {x : M}
    (hg : ContMDiffOn I 𝓘(ℝ, F) n g U) (hU : U ∈ 𝓝 x) :
    ∃ G : C^n⟮I, M; 𝓘(ℝ, F), F⟯, (G : M → F) =ᶠ[𝓝 x] g := by
  have hU' : interior U ∈ 𝓝 x := interior_mem_nhds.mpr hU
  obtain ⟨β, hβ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hU').mem_iff.mp hU'
  refine ⟨⟨fun y ↦ β y • g y, contMDiff_of_tsupport fun y hy ↦ ?_⟩, ?_⟩
  · exact β.contMDiffAt.of_le (mod_cast le_top) |>.smul <| hg.contMDiffAt <|
      mem_interior_iff_mem_nhds.mp <| hβ <| tsupport_smul_subset_left _ _ hy
  · filter_upwards [β.eventuallyEq_one] with y hy
    simp [hy]

/-- **Smooth cutoffs.** A closed set inside an open set of a Hausdorff sigma-compact manifold has
a smooth cutoff with values in `[0, 1]`, topological support in the open set, and equal to one
exactly on the closed set. -/
theorem IsClosed.exists_contMDiff_tsupport_subset_eq_one_iff [SigmaCompactSpace M] {A U : Set M}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ ρ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ρ ∧ (∀ x, ρ x ∈ Icc 0 1) ∧ tsupport ρ ⊆ U ∧
      ∀ x, x ∈ A ↔ ρ x = 1 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- Take Mathlib's cutoff with support an open `V` whose closure lies in `U`.
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  obtain ⟨ρ, hsρ, hrange, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff I hV hA hAV
  refine ⟨ρ, hsρ, fun x ↦ hrange (mem_range_self x), ?_, hone⟩
  rw [tsupport, hsupp]
  exact hVU
