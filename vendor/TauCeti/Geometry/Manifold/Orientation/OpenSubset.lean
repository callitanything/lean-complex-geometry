/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Orientation/OpenSubset.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.Orientation.Atlas
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.Density.Basic
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# Restricting an orientation to an open subset

An open subset `U` of a manifold `M`, charted by the restrictions of the charts of `M`, includes
into `M` by a local diffeomorphism (`TauCeti.isLocalDiffeomorph_subtype_val`). So every orientation
of `M` pulls back to an orientation of `U` (`TauCeti.Manifold.Orientation.restrict`), the unique
one for which the inclusion preserves orientation. Its tangent orientation at a point is that of
`M`, read through the canonical identification `TauCeti.Manifold.tangentSpaceOpenEquiv` of the
tangent spaces (`TauCeti.Manifold.Orientation.map_orientationAt_restrict`).

Restriction is compatible with the usual sources of orientations and with maps.

* **Successive restrictions.** For open subsets `U ≤ W`, the inclusion of `U` into `W` preserves
  the orientations restricted from `M`.
* **Restricted maps.** Let `f : U → V` be the restriction of a map `A : M → M'` to open subsets,
  that is `Subtype.val ∘ f = A ∘ Subtype.val`. Then `f` preserves (reverses) the restricted
  orientations at `x` exactly when `A` preserves (reverses) orientation at `x`
  (`TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_iff_of_comp_eq`), so it has
  the orientation sign of `A` (`TauCeti.Manifold.Orientation.orientationSign_restrict_of_comp_eq`).
  No open subset needs to be a product or a preimage: any `U` with `A(U) ⊆ V` gives such an `f`.
* **Products.** The inclusion of `U × V` into an open subset of `M × M'` preserves orientation
  from the product of the restricted orientations to the restriction of the product orientation
  (`TauCeti.Manifold.Orientation.isOrientationPreservingAt_prod_restrict_of_comp_eq`).
* **Top forms.** The restriction of the orientation of a nowhere-vanishing top form is the
  orientation of its restriction (`TauCeti.Manifold.Orientation.restrict_ofTopForm`).
* **Oriented atlases.** When the coordinate changes of `M` preserve orientation, so do those of
  the open submanifold `U`, whose charts are the restrictions of the charts of `M`; the
  restriction of the orientation of the atlas of `M` is the orientation of the atlas of `U`
  (`TauCeti.Manifold.Orientation.restrict_isOrientedAtlas_orientation`).

## Main definitions

* `TauCeti.Manifold.Orientation.restrict`: the restriction of an orientation to an open subset.

## Main results

* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict`: the inclusion of the open
  subset preserves orientation from the restriction.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_inclusion`: for open subsets
  `U ≤ W`, the inclusion of `U` into `W` preserves the restricted orientations.
* `TauCeti.Manifold.Orientation.eq_restrict_iff`: this property characterizes the restriction.
* `TauCeti.Manifold.Orientation.restrict_neg`: restriction commutes with taking the opposite
  orientation.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_comp_subtype_val_iff`,
  `TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_iff_subtype_val_comp`: a map
  preserves orientation on an open source, or into an open target, exactly as it does on the
  ambient manifolds.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_restrict_iff_of_comp_eq`,
  `TauCeti.Manifold.Orientation.isOrientationReversingAt_restrict_iff_of_comp_eq`,
  `TauCeti.Manifold.Orientation.orientationSign_restrict_of_comp_eq`: restricted maps.
* `TauCeti.Manifold.Orientation.isOrientationPreservingAt_prod_restrict_of_comp_eq`: restriction
  commutes with products.
* `TauCeti.Manifold.Orientation.restrict_ofTopForm`: restriction of the orientation of a top form.
* `TauCeti.Manifold.Orientation.restrict_isOrientedAtlas_orientation`: restriction of the
  orientation of an oriented atlas.
* `TauCeti.Manifold.Orientation.map_orientationAt_restrict`,
  `TauCeti.Manifold.Orientation.orientationAt_restrict`: the tangent orientations of the
  restriction.
-/

public section

noncomputable section

open TopologicalSpace TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {ι : Type*} [Fintype ι]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The restriction of an orientation of `M` to the open subset `U`: its pullback along the
inclusion `U → M`. -/
def restrict (o : Orientation I M ι) (U : Opens M) : Orientation I U ι :=
  o.pullback contMDiff_subtypeVal
    (fun x ↦ (isLocalDiffeomorph_subtype_val (n := 1) x).isInvertible_mfderiv one_ne_zero)
    o.card_eq

/-- The inclusion of an open subset preserves orientation from the restricted orientation. -/
@[simp]
theorem isOrientationPreservingAt_restrict (o : Orientation I M ι) (U : Opens M) (x : U) :
    IsOrientationPreservingAt (o.restrict U) o Subtype.val x :=
  isOrientationPreservingAt_pullback _ _ _ _ x

/-- For open subsets `U ≤ W`, the inclusion of `U` into `W` preserves the orientations restricted
from `M`. -/
@[simp]
theorem isOrientationPreservingAt_restrict_inclusion (o : Orientation I M ι) {U W : Opens M}
    (h : U ≤ W) (x : U) :
    IsOrientationPreservingAt (o.restrict U) (o.restrict W) (Opens.inclusion h) x :=
  -- The inclusion of `W` into `M` after the inclusion of `U` into `W` is the inclusion of `U`.
  .of_comp (o.isOrientationPreservingAt_restrict W _) (o.isOrientationPreservingAt_restrict U x)
    ((contMDiff_inclusion h).mdifferentiableAt one_ne_zero)

/-! ### Maps on open subsets -/

/-! ### Orientations of top forms and of oriented atlases -/

end TauCeti.Manifold.Orientation
