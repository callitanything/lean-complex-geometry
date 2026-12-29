/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Prism.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Normalized
public import Mathlib.Topology.Homotopy.Basic

/-!
# Cubical prisms

A homotopy sweeps an `n`-cube out into an `(n + 1)`-cube, with time as the first coordinate.
This construction preserves Massey's degeneracies, so it induces a degree-one operator on
normalized cubical chains. With the boundary convention `∑ i, (-1)^i (face i 0 - face i 1)`,
we take the negative of the swept cube. The resulting identity is
`∂ prism + prism ∂ = map g - map f` for a homotopy from `f` to `g`.

Sweeping with time as the **last** coordinate instead gives `prismLast`. With the sign
`(-1) ^ (n + 1)` on `n`-chains it satisfies the same identity. The two operators suit different
actions of a monoid on the space: placing time first keeps the coordinates of a chain acting on
the right after those of the swept cube, and placing time last keeps the coordinates of a chain
acting on the left before them; the module operators built from them are in
`TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Prism`.

A map along which the homotopy does not depend on time pushes the prism to zero
(`TauCeti.NormalizedCubicalChain.map_prism_eq_zero`): every swept cube becomes degenerate in its
time coordinate.

In particular, a contraction supplies explicit fillings of cycles. These fillings give the
acyclicity of the standard cubes needed by the acyclic-models comparison of cubical and
simplicial chains.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
-/

public section

noncomputable section

open unitInterval Finsupp

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {f g : C(X, Y)}

namespace SingularCube

/-- The cube swept out by a homotopy, with time as the first coordinate. -/
def prism (H : ContinuousMap.Homotopy f g) {n : ℕ} (c : SingularCube X n) :
    SingularCube Y (n + 1) where
  toFun x := H (x 0, c (Fin.tail x))
  continuous_toFun := by fun_prop

@[simp]
theorem prism_apply (H : ContinuousMap.Homotopy f g) {n : ℕ} (c : SingularCube X n)
    (x : Fin (n + 1) → I) : prism H c x = H (x 0, c (Fin.tail x)) :=
  (rfl)

/-- The time faces of a prism are the two endpoint maps. -/
@[simp]
theorem face_zero_prism (H : ContinuousMap.Homotopy f g) {n : ℕ} (c : SingularCube X n) :
    face 0 0 (prism H c) = f.comp c := by
  ext x
  simp [Fin.insertNth_zero']

@[simp]
theorem face_one_prism (H : ContinuousMap.Homotopy f g) {n : ℕ} (c : SingularCube X n) :
    face 0 1 (prism H c) = g.comp c := by
  ext x
  simp [Fin.insertNth_zero']

/-- Taking a spatial face commutes with sweeping out the cube. -/
@[simp]
theorem face_succ_prism (H : ContinuousMap.Homotopy f g) {n : ℕ}
    (c : SingularCube X (n + 1)) (i : Fin (n + 1)) (t : I) :
    face i.succ t (prism H c) = prism H (face i t c) := by
  ext x
  rw [face_apply, prism_apply, prism_apply, face_apply]
  rw [← Fin.cons_self_tail x, Fin.insertNth_succ_cons]
  simp

end SingularCube

namespace CubicalChain

variable (R : Type*) [Ring R]

end CubicalChain

namespace NormalizedCubicalChain

variable (R : Type*) [Ring R]

end NormalizedCubicalChain

/-! ### Prisms with time last -/

namespace SingularCube

end SingularCube

namespace CubicalChain

variable (R : Type*) [Ring R]

end CubicalChain

namespace NormalizedCubicalChain

variable (R : Type*) [Ring R]

end NormalizedCubicalChain

end TauCeti
