/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Comparison/Relative/Cube/Face.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Cube.Pair

/-!
# The boundary of the fundamental class of the cube at the points of its faces

The connecting morphism `Hₘ₊₂(Iᵐ⁺², ∂Iᵐ⁺²) ⟶ Hₘ₊₁(∂Iᵐ⁺²)` of normalized cubical homology sends the
class of the identity cube to the class of its boundary, the signed sum `∑ᵢ (-1)ⁱ (∂ᵢ⁰ - ∂ᵢ¹)` of
the faces of the cube (`TauCeti.cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle`). This file reads
that class in the local homology of `∂Iᵐ⁺²` at a point of the interior of one face.

For `i : Fin (m + 2)` and `t ∈ {0, 1}`, the face `∂ᵢᵗ` of `Iᵐ⁺²` is the cube `x ↦ i.insertNth t x`,
read in the boundary `∂Iᵐ⁺²` (`TauCeti.cubeBoundaryFace`). Let `a = ∂ᵢᵗ(y)` be the image of a point
`y` of the interior of `Iᵐ⁺¹`. Every other face misses `a`, and the face `∂ᵢᵗ` carries `∂Iᵐ⁺¹` off
`a`, so it is a map of pairs `(Iᵐ⁺¹, ∂Iᵐ⁺¹) ⟶ (∂Iᵐ⁺², ∂Iᵐ⁺² ∖ {a})`. In the local homology
`Hₘ₊₁(∂Iᵐ⁺², ∂Iᵐ⁺² ∖ {a}; k)`, with coefficients in any ring `k`, the image of the boundary of the
fundamental class `[Iᵐ⁺², ∂Iᵐ⁺²]` is therefore the image of the fundamental class
`[Iᵐ⁺¹, ∂Iᵐ⁺¹]` under this face, with the sign of the face in the boundary of the identity cube:

* `(-1)ⁱ` for the face `t = 0`
  (`TauCeti.homologyMap_cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle_face_zero`);
* `-(-1)ⁱ` for the face `t = 1`
  (`TauCeti.homologyMap_cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle_face_one`).

This is the cube case of the comparison that fundamental chains of manifolds with corners need
over the integers: at an interior point of each codimension-one face, the boundary of the
fundamental class relative to the boundary is compared with the fundamental class of the face, up
to a sign that integral coefficients see. The face condition of
`TauCeti.TwistingChainSystem.exists_isRepresenting_of_faces` asks for this comparison on the
compactified trajectory spaces, whose faces are products. Over a ring in which `-1 = 1`, such as
`ZMod 2`, the signs disappear.

## Main definitions

* `TauCeti.cubeBoundaryFace`: the face `∂ᵢᵗ` of `Iᵐ⁺²`, as a singular cube of `∂Iᵐ⁺²`.
* `TauCeti.cubeBoundaryFaceLocalPair`: the local pair `(∂Iᵐ⁺², ∂Iᵐ⁺² ∖ {∂ᵢᵗ(y)})`.

## Main results

* `TauCeti.cubicalBoundaryChainOfCube_upCube`: the boundary of the identity cube of `Iᵐ⁺²` is the
  signed sum `∑ᵢ (-1)ⁱ (∂ᵢ⁰ - ∂ᵢ¹)` of the faces `cubeBoundaryFace`.
* `TauCeti.homologyMap_cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle_face_zero`,
  `TauCeti.homologyMap_cubicalHomologyδ_homologyπ_cubeBoundaryPairCycle_face_one`: at an interior
  point of the face `∂ᵢᵗ`, the boundary of `[Iᵐ⁺², ∂Iᵐ⁺²]` is `(-1)ⁱ`, respectively `-(-1)ⁱ`, times
  the image of `[Iᵐ⁺¹, ∂Iᵐ⁺¹]` under the face.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II (the boundary of a
  singular cube).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), Lemma 2.2 (fundamental chains of manifolds with corners).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 5.2.6.
-/

public section

noncomputable section

open CategoryTheory Limits Set
open scoped unitInterval Topology

universe u

namespace TauCeti

/-! ### The faces of the cube in its boundary -/

section Face

variable (m : ℕ) (i : Fin (m + 2)) {t : I} (ht : t = 0 ∨ t = 1)

/-- The face `∂ᵢᵗ` of the cube `Iᵐ⁺²`, for `t ∈ {0, 1}`: the face `x ↦ i.insertNth t x` of the
identity cube, read as a singular cube of the boundary `∂Iᵐ⁺²`. -/
def cubeBoundaryFace : SingularCube (cubeBoundaryPair.{u} (m + 1 + 1)).snd (m + 1) :=
  (cubeBoundaryPair.{u} (m + 1 + 1)).liftSnd (SingularCube.face i t
      (upCube.{u} (m + 1 + 1) : SingularCube (cubeBoundaryPair.{u} (m + 1 + 1)).fst (m + 1 + 1)))
    (TopPair.face_mem_range_map (mapsTo_upCube_boundary (m + 1 + 1)) i ht)

/-- The face `∂ᵢᵗ` of the identity cube, lifted to the boundary `∂Iᵐ⁺²`, is `cubeBoundaryFace`. -/
theorem liftSnd_face_upCube
    (h : ∀ x, SingularCube.face i t (upCube.{u} (m + 1 + 1) :
      SingularCube (cubeBoundaryPair.{u} (m + 1 + 1)).fst (m + 1 + 1)) x ∈
        range (cubeBoundaryPair.{u} (m + 1 + 1)).map) :
    (cubeBoundaryPair.{u} (m + 1 + 1)).liftSnd (SingularCube.face i t
        (upCube.{u} (m + 1 + 1) : SingularCube (cubeBoundaryPair.{u} (m + 1 + 1)).fst (m + 1 + 1)))
        h =
      cubeBoundaryFace m i ht :=
  (rfl)

/-- Pushed into the cube `Iᵐ⁺²`, the face `cubeBoundaryFace` is the face `∂ᵢᵗ` of the identity
cube. -/
theorem map_comp_cubeBoundaryFace :
    (cubeBoundaryPair.{u} (m + 1 + 1)).map.hom.comp (cubeBoundaryFace m i ht) =
      SingularCube.face i t
        (upCube.{u} (m + 1 + 1) :
          SingularCube (cubeBoundaryPair.{u} (m + 1 + 1)).fst (m + 1 + 1)) := by
  rw [← liftSnd_face_upCube m i ht (TopPair.face_mem_range_map (mapsTo_upCube_boundary _) i ht)]
  exact ContinuousMap.ext fun x ↦ TopPair.map_liftSnd (X := cubeBoundaryPair.{u} (m + 1 + 1)) _ _ x

/-- The face `∂ᵢᵗ` sends `x` to the point `i.insertNth t x` of the cube. -/
theorem val_cubeBoundaryFace_apply (x : I^(Fin (m + 1))) :
    (cubeBoundaryFace.{u} m i ht x).val = ULift.up (i.insertNth t x) :=
  -- The embedding of `∂Iᵐ⁺²` is the inclusion of the subtype, and the identity cube is `ULift.up`.
  (ContinuousMap.congr_fun (map_comp_cubeBoundaryFace m i ht) x).trans
    (SingularCube.face_apply i t _ x)

variable {m i ht} {y : I^(Fin (m + 1))}

end Face

/-! ### The boundary of the fundamental class at a point of a face -/

section Boundary

variable (k : Type u) [Ring k] {m : ℕ} (i : Fin (m + 2)) {t : I} (ht : t = 0 ∨ t = 1)
  {y : I^(Fin (m + 1))} (hy : y ∉ Cube.boundary (Fin (m + 1)))

/-- **The boundary of the identity cube of `Iᵐ⁺²`**, as a chain of `∂Iᵐ⁺²`, is the signed sum
`∑ᵢ (-1)ⁱ (∂ᵢ⁰ - ∂ᵢ¹)` of its faces. -/
theorem cubicalBoundaryChainOfCube_upCube (m : ℕ) :
    TopPair.cubicalBoundaryChainOfCube k _ (mapsTo_upCube_boundary.{u} (m + 1 + 1)) =
      ∑ i : Fin (m + 2), (-1 : k) ^ (i : ℕ) •
        (NormalizedCubicalChain.ofCube _ k (cubeBoundaryFace m i (.inl rfl)) -
          NormalizedCubicalChain.ofCube _ k (cubeBoundaryFace m i (.inr rfl))) :=
  TopPair.cubicalBoundaryChainOfCube_def k _ _

end Boundary

end TauCeti
