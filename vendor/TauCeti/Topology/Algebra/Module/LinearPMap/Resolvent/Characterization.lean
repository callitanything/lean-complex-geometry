/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Algebra/Module/LinearPMap/Resolvent/Characterization.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Module.LinearPMap
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Characterizations of resolvent points of partial linear maps

For a partial linear map `A : X →ₗ.[𝕜] X`, a scalar `lambda` lies in
`LinearPMap.continuousResolventSet A` when the shift `lambda • I - A : D(A) → X` has a continuous
linear two-sided inverse. This file characterizes this condition through the shift alone.

* `LinearPMap.isResolventAt_iff_surjective_and_apply_smul_sub`: a continuous linear map inverts
  the shift exactly when the shift is surjective and the map is a left inverse of it. The
  right-inverse identity and the domain condition are then automatic.
* `LinearPMap.mem_continuousResolventSet_iff_isClosed_denseRange_apply_smul_sub`: `lambda` is a
  resolvent point exactly when the shift has closed dense range and its inverse on that range
  extends to a continuous linear operator on all of `X`. A left inverse forces the shift to be
  injective, so the extension condition is exactly the statement that the inverse on the range
  extends.
* `LinearPMap.IsResolventAt.isClosed`: an operator with a resolvent point is closed, its graph
  being the zero set of the continuous map `(x, w) ↦ R (lambda • x - w) - x`.

The normed forms, with a lower bound in place of the extension and the closed graph theorem for
closed operators, are in `TauCeti.Analysis.Normed.Operator.Resolvent.Characterization`.

## References

T. Kato, *Perturbation Theory for Linear Operators*, Section III.5.2;
Engel--Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Section IV.1.
-/

public section

namespace LinearPMap

section Ring

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜} {R : X →L[𝕜] X}

/-- A continuous linear map inverts `lambda • I - A` exactly when the shift maps `D(A)` onto `X`
and the map is a left inverse of the shift on `D(A)`. -/
theorem isResolventAt_iff_surjective_and_apply_smul_sub :
    IsResolventAt A lambda R ↔
      Function.Surjective (fun x : A.domain => lambda • (x : X) - A x) ∧
        ∀ x : A.domain, R (lambda • (x : X) - A x) = x := by
  refine ⟨fun h => ⟨h.smul_sub_surjective, h.apply_smul_sub⟩, fun ⟨hsurj, hR⟩ => ?_⟩
  have hmem (y : X) : R y ∈ A.domain := by
    obtain ⟨x, rfl⟩ := hsurj y
    rw [hR x]
    exact x.property
  refine ⟨hmem, fun y => ?_, hR⟩
  obtain ⟨x, rfl⟩ := hsurj y
  rw [congrArg A (Subtype.ext (hR x) : (⟨_, hmem _⟩ : A.domain) = x), hR x]

end Ring

section CommRing

variable {𝕜 X : Type*} [CommRing 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X] [T2Space X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜} {R : X →L[𝕜] X}

end CommRing

end LinearPMap

end
