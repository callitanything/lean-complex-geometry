/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/HomotopyEquiv/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.Path
import TauCeti.Topology.Homotopy.Contractible

/-!
# Homotopy equivalences: path connectedness, products, and slices of a cylinder

A homotopy equivalence `e : X ≃ₕ Y` is not surjective, so path connectedness of `Y` cannot be
read off from the image of a path in `X`. What replaces surjectivity is the trace of the
homotopy `e.toFun ∘ e.invFun ≃ id`: evaluated at a point `y`, it is a path from
`e.toFun (e.invFun y)` to `y`. Two points of `Y` are therefore joined to points in the image of
`e.toFun`, which are joined to each other because `X` is path connected.

This is the prerequisite for the base-point-free homotopy-group statements in
`TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv`, which need the target space to be path
connected before base-point change is available there. The file also records that the product
`ContinuousMap.HomotopyEquiv.prodCongr` of two homotopy equivalences acts componentwise, and that
the projection `X × Y → X` is a homotopy equivalence when `Y` is contractible.

Finally, the file records that a cylinder `X × [a, b]` is homotopy equivalent to `X`
through any of its slices `X × {t}`: the interval deforms linearly onto the point `t`. This is how
the two ends of a cylinder are seen to induce isomorphisms on homology.
In the same way, a product `X × E` with a real vector space `E` deforms onto its zero section
`X × {0}` by scaling the second factor.

It also records that inverting a homotopy equivalence twice gives it back, and that a left and
a right homotopy inverse of the same map are homotopic, so that a one-sided homotopy inverse of a
homotopy equivalence is automatically two-sided, and that a map homotopic to a homotopy
equivalence is one too, with the same homotopy inverse.

## Main declarations

* `ContinuousMap.HomotopyEquiv.symm_symm`: the double inverse of a homotopy equivalence is itself.
* `ContinuousMap.HomotopyEquiv.nonempty` and `ContinuousMap.HomotopyEquiv.nonempty_iff`:
  nonemptiness is invariant under homotopy equivalence.
* `ContinuousMap.Homotopic.preconnectedSpace_of_comp_homotopic_id`,
  `ContinuousMap.Homotopic.connectedSpace_of_comp_homotopic_id`: (pre)connectedness passes to
  homotopy retracts.
* `ContinuousMap.HomotopyEquiv.preconnectedSpace`, `ContinuousMap.HomotopyEquiv.connectedSpace`:
  a space homotopy equivalent to a (pre)connected space is (pre)connected; the `_iff` forms say
  that homotopy equivalent spaces are simultaneously (pre)connected.
* `ContinuousMap.Homotopic.pathConnectedSpace_of_comp_homotopic_id`: path connectedness passes to
  homotopy retracts.
* `ContinuousMap.HomotopyEquiv.pathConnectedSpace`,
  `ContinuousMap.HomotopyEquiv.pathConnectedSpace_iff`: a space homotopy equivalent to a path
  connected space is path connected, so homotopy equivalent spaces are simultaneously path
  connected.
* `ContinuousMap.HomotopyEquiv.zerothHomotopyCongr`: a homotopy equivalence induces a bijection
  of the sets of path components.
* `ContinuousMap.HomotopyEquiv.prodCongr_apply`, `ContinuousMap.HomotopyEquiv.prodCongr_symm_apply`:
  the product of two homotopy equivalences and its homotopy inverse act componentwise.
* `ContinuousMap.HomotopyEquiv.prodContractibleAt`: for `Y` contractible and any point `y` of `Y`,
  the inclusion of the slice `x ↦ (x, y)` is a homotopy equivalence `X ≃ₕ X × Y`, with homotopy
  inverse the projection.
* `ContinuousMap.HomotopyEquiv.prodContractible`: the homotopy equivalence `X × Y ≃ₕ X` given by
  the projection, for `Y` contractible.
* `ContinuousMap.HomotopyEquiv.prodIcc`: the slice `x ↦ (x, t)` is a homotopy equivalence
  `X ≃ₕ X × [a, b]`, with homotopy inverse the projection.
* `ContinuousMap.HomotopyEquiv.prodZeroSection`: for a real vector space `E`, the zero section
  `x ↦ (x, 0)` is a homotopy equivalence `X ≃ₕ X × E`, with homotopy inverse the projection.
* `ContinuousMap.Homotopic.homotopic_of_comp_homotopic_id`: a left and a right homotopy inverse
  of the same map are homotopic.
* `ContinuousMap.Homotopic.comp_homotopic_id_of_comp_homotopic_id`: a left homotopy inverse that
  has a left homotopy inverse itself is a right homotopy inverse.
* `ContinuousMap.HomotopyEquiv.comp_toFun_homotopic_id_iff_toFun_comp_homotopic_id`: a map is a
  left homotopy inverse of a homotopy equivalence if and only if it is a right homotopy inverse.
* `ContinuousMap.HomotopyEquiv.ofHomotopic`: a map homotopic to a homotopy equivalence is a
  homotopy equivalence.
-/

public section

namespace ContinuousMap

open scoped ContinuousMap

variable {X Y Z Z' : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace Z']

/-- Inverting a homotopy equivalence twice gives it back. -/
@[simp]
theorem HomotopyEquiv.symm_symm (e : X ≃ₕ Y) : e.symm.symm = e :=
  rfl

variable (X) in
/-- **Each slice of a product with a contractible space is a homotopy equivalence.** For
contractible `Y` and a point `y` of `Y`, the inclusion of the slice `x ↦ (x, y)` is a homotopy
equivalence `X ≃ₕ X × Y`, with homotopy inverse the projection: a homotopy from the constant map
at `y` to the identity of `Y` moves the second coordinate. This homotopy need not fix the slice. -/
def HomotopyEquiv.prodContractibleAt [ContractibleSpace Y] (y : Y) : X ≃ₕ X × Y where
  toFun := (ContinuousMap.id X).prodMk (const X y)
  invFun := fst
  left_inv := Homotopic.refl _
  right_inv := by
    -- Projecting and then including the slice is `id × const y`, homotopic to `id × id`.
    have h := (Homotopic.refl (ContinuousMap.id X)).prodMap
      (homotopic_of_contractibleSpace (const Y y) (ContinuousMap.id Y))
    convert h using 1 <;> ext <;> rfl

variable (X Y) in
/-- The projection `X × Y → X` is a homotopy equivalence when `Y` is contractible: its homotopy
inverse includes `X` at a point of `Y` to which `Y` contracts. -/
noncomputable def HomotopyEquiv.prodContractible [ContractibleSpace Y] :
    (X × Y) ≃ₕ X :=
  (HomotopyEquiv.prodContractibleAt X (id_nullhomotopic Y).choose).symm

/-- The underlying map of the homotopy equivalence `X × Y ≃ₕ X` for contractible `Y` is the
projection. -/
theorem HomotopyEquiv.prodContractible_toFun [ContractibleSpace Y] :
    (HomotopyEquiv.prodContractible X Y).toFun = fst :=
  (rfl)

section ZeroSection

variable (X) (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

end ZeroSection

/-- **Left and right homotopy inverses are homotopic.** If `l ∘ f ≃ id` and `f ∘ r ≃ id`, then
`l ≃ l f r ≃ r`. In particular `f` is then a homotopy equivalence, with `l` and `r` both two-sided
homotopy inverses. -/
theorem Homotopic.homotopic_of_comp_homotopic_id {f : C(X, Y)}
    {l r : C(Y, X)} (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hr : (f.comp r).Homotopic (ContinuousMap.id Y)) : l.Homotopic r := by
  have h₁ := (Homotopic.refl l).comp hr.symm
  have h₂ := hl.comp (Homotopic.refl r)
  simp only [comp_id, id_comp, comp_assoc] at h₁ h₂
  exact h₁.trans h₂

/-- **A left homotopy inverse with its own left homotopy inverse is a right homotopy inverse.** If
`l ∘ f ≃ id` and `k ∘ l ≃ id`, then `k ≃ f` as left and right homotopy inverses of `l`, so
`f ∘ l ≃ k ∘ l ≃ id`. -/
theorem Homotopic.comp_homotopic_id_of_comp_homotopic_id {f : C(X, Y)}
    {l : C(Y, X)} {k : C(X, Y)} (hl : (l.comp f).Homotopic (ContinuousMap.id X))
    (hk : (k.comp l).Homotopic (ContinuousMap.id Y)) :
    (f.comp l).Homotopic (ContinuousMap.id Y) :=
  ((hk.homotopic_of_comp_homotopic_id hl).symm.comp (.refl l)).trans hk

/-- **A one-sided homotopy inverse of a homotopy equivalence is two-sided.** For `e : X ≃ₕ Y` and
`g : C(Y, X)`, `g ∘ e ≃ id` if and only if `e ∘ g ≃ id`. A left homotopy inverse `g` is homotopic
to the right homotopy inverse `e⁻¹`, so `e ∘ g ≃ e ∘ e⁻¹ ≃ id`. Conversely, a right homotopy
inverse `g` is a left one by `ContinuousMap.Homotopic.comp_homotopic_id_of_comp_homotopic_id`,
since `e` has the left homotopy inverse `e⁻¹`. -/
theorem HomotopyEquiv.comp_toFun_homotopic_id_iff_toFun_comp_homotopic_id
    (e : X ≃ₕ Y) {g : C(Y, X)} :
    (g.comp e.toFun).Homotopic (ContinuousMap.id X) ↔
      (e.toFun.comp g).Homotopic (ContinuousMap.id Y) :=
  ⟨fun hg ↦ ((Homotopic.refl e.toFun).comp
      (hg.homotopic_of_comp_homotopic_id e.right_inv)).trans e.right_inv,
    fun hg ↦ hg.comp_homotopic_id_of_comp_homotopic_id e.left_inv⟩

end ContinuousMap
