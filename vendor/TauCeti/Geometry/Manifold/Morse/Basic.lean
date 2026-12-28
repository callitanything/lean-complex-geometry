/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Morse functions on smooth manifolds

This file lifts nondegenerate critical points and Morse functions from normed spaces to smooth
manifolds without boundary. A critical point is nondegenerate when the coordinate expression of
the function in the preferred extended chart has a nondegenerate critical point in the sense of
`TauCeti.IsNondegenerateCriticalPoint`. The latter notion is invariant under smooth changes of
coordinates, so this is the usual intrinsic definition.

`IsMorseOn I f s` additionally requires `f` to be smooth on `s` and every critical point in `s`
to be nondegenerate. The smoothness condition is what distinguishes a Morse function from the
weaker normed-space predicate `HasNondegenerateCriticalPointsOn`, which deliberately imposes no
regularity away from critical points. On a normed vector space, the manifold definitions reduce
exactly to the existing calculus definitions.

This is the manifold-level starting point for Morse homology: stable and unstable manifolds,
Morse--Smale trajectory spaces, and the Morse differential are attached to a Morse function on a
manifold, rather than to a function on one global coordinate space.

## Main declarations

* `TauCeti.IsManifoldNondegenerateCriticalPoint`: a nondegenerate critical point of a
  real-valued function on a smooth manifold.
* `TauCeti.IsManifoldNondegenerateCriticalPoint.contMDiffAt`: such a function is `C²` at the point.
* `Filter.EventuallyEq.isManifoldNondegenerateCriticalPoint_iff`: nondegeneracy at a point depends
  only on the germ of the function there.
* `TauCeti.IsMorseOn`: a smooth function whose critical points in a set are nondegenerate.
* `TauCeti.IsMorse`: a Morse function on the whole manifold.
* `TauCeti.isManifoldNondegenerateCriticalPoint_modelSpace_iff` and
  `TauCeti.isMorseOn_modelSpace_iff`: comparison with the normed-space definitions.

The definition follows Audin--Damian, *Morse Theory and Floer Homology*, Chapter 1.
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
variable [TopologicalSpace M] [ChartedSpace H M]
variable {f g : M → ℝ} {s t : Set M} {x : M}

/-- A point `x` is a nondegenerate critical point of `f` when, in the preferred extended chart at
`x`, the coordinate expression of `f` has a nondegenerate critical point. As with `mfderiv` and
`ContMDiff`, the definition carries no smoothness or boundary hypotheses; it is the intended
chart-independent notion when `I.Boundaryless` and `IsManifold I ∞ M` hold, and results relying on
intrinsic meaning assume these. For models with boundary the unconstrained Hessian is not the
boundary Morse condition, which is a different theory. -/
def IsManifoldNondegenerateCriticalPoint (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) :
    Prop :=
  IsNondegenerateCriticalPoint (f ∘ (extChartAt I x).symm) (extChartAt I x x)

/-- The coordinate characterization of a nondegenerate critical point. -/
theorem isManifoldNondegenerateCriticalPoint_iff (I : ModelWithCorners ℝ E H) :
    IsManifoldNondegenerateCriticalPoint I f x ↔
      IsNondegenerateCriticalPoint (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  Iff.rfl

/-- A function with a nondegenerate critical point is `C²` there. -/
theorem IsManifoldNondegenerateCriticalPoint.contMDiffAt {I : ModelWithCorners ℝ E H}
    (h : IsManifoldNondegenerateCriticalPoint I f x) : ContMDiffAt I 𝓘(ℝ) 2 f x :=
  contMDiffAt_iff_source.2 <| contMDiffWithinAt_iff_contDiffWithinAt.2
    (((isManifoldNondegenerateCriticalPoint_iff I).mp h).contDiffAt.contDiffWithinAt)

/-- Nondegeneracy of a critical point depends only on the germ of the function there. -/
theorem IsManifoldNondegenerateCriticalPoint.congr_of_eventuallyEq {I : ModelWithCorners ℝ E H}
    (h : IsManifoldNondegenerateCriticalPoint I f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsManifoldNondegenerateCriticalPoint I g x := by
  rw [isManifoldNondegenerateCriticalPoint_iff] at h ⊢
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  exact h.congr_of_eventuallyEq (hfg.comp_tendsto ht)

/-- A function is Morse on `s` when it is smooth there and every critical point in `s` is a
nondegenerate critical point. Criticality is tested in the same preferred coordinates used by
`IsManifoldNondegenerateCriticalPoint`; on a vector space this is exactly `fderiv ℝ f x = 0`. -/
def IsMorseOn (I : ModelWithCorners ℝ E H) (f : M → ℝ) (s : Set M) : Prop :=
  ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ f s ∧
    ∀ x, x ∈ s →
      fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 →
        IsManifoldNondegenerateCriticalPoint I f x

/-- The introduction and elimination rule for a function being Morse on a set. -/
theorem isMorseOn_iff {I : ModelWithCorners ℝ E H} :
    IsMorseOn I f s ↔
      ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ f s ∧
        ∀ x, x ∈ s →
          fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 →
            IsManifoldNondegenerateCriticalPoint I f x :=
  Iff.rfl

/-- A function which is Morse on a set is smooth there. -/
theorem IsMorseOn.contMDiffOn {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f s) : ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ f s :=
  h.1

/-- Every critical point of a function which is Morse on `s` is a nondegenerate critical point. -/
theorem IsMorseOn.isManifoldNondegenerateCriticalPoint {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f s) (hx : x ∈ s)
    (hcrit : fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0) :
    IsManifoldNondegenerateCriticalPoint I f x :=
  h.2 x hx hcrit

/-- The restriction of a Morse function to a smaller set is Morse there. -/
theorem IsMorseOn.mono {I : ModelWithCorners ℝ E H}
    (h : IsMorseOn I f t) (hst : s ⊆ t) : IsMorseOn I f s :=
  ⟨h.contMDiffOn.mono hst, fun _ hx ↦ h.isManifoldNondegenerateCriticalPoint (hst hx)⟩

/-- Being Morse is a local property: a function is Morse on `s` if each point of `s` has a
neighbourhood on which it is Morse. -/
theorem isMorseOn_of_forall_exists_mem_nhds {I : ModelWithCorners ℝ E H}
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, IsMorseOn I f t) : IsMorseOn I f s := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨t, ht, hft⟩ := h x hx
    exact (hft.contMDiffOn.contMDiffAt ht).contMDiffWithinAt
  · obtain ⟨t, ht, hft⟩ := h x hx
    exact hft.isManifoldNondegenerateCriticalPoint (mem_of_mem_nhds ht)

/-- A function which agrees on an open set with a function Morse there is Morse there. -/
theorem IsMorseOn.congr {I : ModelWithCorners ℝ E H} (h : IsMorseOn I f s) (hs : IsOpen s)
    (hfg : EqOn g f s) : IsMorseOn I g s := by
  refine ⟨h.contMDiffOn.congr hfg, fun x hx hcrit ↦ ?_⟩
  have hgf : g =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hs.mem_nhds hx) hfg
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  have hchart : g ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
      f ∘ (extChartAt I x).symm :=
    hgf.comp_tendsto ht
  rw [hchart.fderiv_eq] at hcrit
  exact (h.isManifoldNondegenerateCriticalPoint hx hcrit).congr_of_eventuallyEq hgf.symm

/-- A Morse function is a function which is Morse on the whole manifold. -/
def IsMorse (I : ModelWithCorners ℝ E H) (f : M → ℝ) : Prop :=
  IsMorseOn I f univ

/-- Being Morse on the whole manifold is being a Morse function. -/
@[simp]
theorem isMorseOn_univ {I : ModelWithCorners ℝ E H} : IsMorseOn I f univ ↔ IsMorse I f :=
  Iff.rfl

/-- Every function is Morse on the empty set. -/
@[simp]
theorem isMorseOn_empty {I : ModelWithCorners ℝ E H} : IsMorseOn I f ∅ :=
  ⟨contMDiffOn_empty, fun _ hx ↦ hx.elim⟩

/-- A Morse function is smooth. -/
theorem IsMorse.contMDiff {I : ModelWithCorners ℝ E H}
    (h : IsMorse I f) : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f := by
  rw [IsMorse] at h
  rw [← contMDiffOn_univ]
  exact h.contMDiffOn

/-- Every critical point of a Morse function is a nondegenerate critical point. -/
theorem IsMorse.isManifoldNondegenerateCriticalPoint {I : ModelWithCorners ℝ E H}
    (h : IsMorse I f)
    (hcrit : fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0) :
    IsManifoldNondegenerateCriticalPoint I f x := by
  rw [IsMorse] at h
  exact h.isManifoldNondegenerateCriticalPoint (mem_univ x) hcrit

end TauCeti

end
