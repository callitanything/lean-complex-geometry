/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/Extension/NDRPair.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Algebra.Algebra
public import TauCeti.Topology.ContinuousMap.ApplyProdMk
public import TauCeti.Topology.Homotopy.Extension.Basic

/-!
# NDR pairs

An *NDR pair* (neighbourhood deformation retract pair) `(X, A)` consists of a subset `A ⊆ X`
presented by explicit data: a control function `u : X → I` whose zero set is exactly `A`, and a
deformation `H : I × X → X` starting at the identity, fixing `A` pointwise, and carrying every
point with `u x < 1` into `A` at time `1`.

For an NDR pair, the bottom-and-sides subspace `J = {0} × X ∪ I × A` of the cylinder `I × X`
(`TauCeti.cylinderExtensionDomain A`) is again the zero set of an explicit control function,
`(t, x) ↦ t * u x`, and is a strong deformation retract of the cylinder by the explicit deformation
`(s, t, x) ↦ (t - s * min t (u x), H (s * min 1 (t / u x), x))`. At time `1` every point of the
cylinder lands in `J`, including the corner case `u x = t = 1`. Consequently `A` has the homotopy
extension property, and the pair `(I × X, J)` satisfies the hypotheses of the fixed-data relative
lifting theorem for Hurewicz fibrations
(`TauCeti.HasHomotopyLiftingProperty.zeroSetSDR_liftingInclusion`).

Continuity of the deformation along the zero set, where the formula divides by zero, rests on
the compactness argument `ContinuousMap.continuous_apply_prodMk_of_fixed`.

Conversely, a closed subset with the homotopy extension property carries NDR data (Strøm): if
`r` retracts the cylinder onto `J`, its second coordinate is a deformation, and
`x ↦ ⨆ t, t - (r (t, x)).1`, the largest amount by which `r` lowers a point over `x`, is a control
function (`TauCeti.NDRPair.ofRetraction`). So the closed cofibrations are exactly the subsets
admitting NDR data (`TauCeti.nonempty_ndrPair_iff`). NDR pairs `(X, A)` and `(Y, B)` have a
product `(X × Y, A × Y ∪ X × B)` (`TauCeti.NDRPair.prod`, following Steenrod and May), with
control the minimum of the two controls; this gives Strøm's product theorem for closed
cofibrations.

NDR data usually comes from a neighbourhood `U` of `A` that deformation retracts onto `A`
relative to `A`, together with a function `f : X → I` vanishing exactly on `A` and less than one
only on `U`. `TauCeti.NDRPair.ofHomotopyRel` cuts the deformation off where `3 / 4 ≤ f`, so that
it extends by the identity to all of `X`, and takes `min 1 (2 f)` as control function.

## Main declarations

* `TauCeti.NDRPair A`: NDR data for `A ⊆ X`.
* `TauCeti.NDRPair.cylinderControl`: the control function `(t, x) ↦ t * u x` of `J`.
* `TauCeti.NDRPair.cylinderDeformation`: the deformation of the cylinder onto `J`, with
  `TauCeti.NDRPair.cylinderDeformation_one_mem`.
* `TauCeti.NDRPair.cylinderRetraction`, `TauCeti.NDRPair.cylinderHomotopyRel`: the resulting
  strong deformation retraction of the cylinder onto `J`.
* `TauCeti.NDRPair.hasHomotopyExtensionProperty`: the subset of an NDR pair has the homotopy
  extension property.
* `TauCeti.NDRPair.restrict`: NDR data restricted to a subspace which its deformation keeps
  invariant.
* `TauCeti.NDRPair.ofRetraction`, `TauCeti.nonempty_ndrPair_iff`: **Strøm's theorem**, NDR data
  for a closed subset from a retraction of the cylinder, so that a subset admits NDR data exactly
  when it is closed and has the homotopy extension property.
* `TauCeti.NDRPair.prod`: the product of two NDR pairs.
* `TauCeti.NDRPair.ofHomotopyRel`: NDR data from a deformation of a neighbourhood `U ⊇ A` onto
  `A`, relative to `A`, and a function vanishing exactly on `A` that is less than one only on `U`.
* `TauCeti.hasHomotopyExtensionProperty_singleton_unitInterval`: every singleton `{t₀}` in `I` has
  the homotopy extension property.

## References

* N. E. Steenrod, *A convenient category of topological spaces*, Michigan Math. J. 14 (1967),
  133–152, Section 6, for NDR pairs and their products.
* J. P. May, *A Concise Course in Algebraic Topology*, Chapter 6, Section 4, for the product of
  NDR pairs.
* A. Strøm, *Note on cofibrations II*, Math. Scand. 22 (1968), 130–142, for the control
  function of a closed cofibration and for products.
-/

public section

open Set unitInterval

universe u v

namespace TauCeti

variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- NDR data for a subset `A ⊆ X`: a control function `u : X → I` vanishing exactly on `A`, and
a deformation `H : I × X → X` of the identity which fixes `A` pointwise and carries every point
with `u x < 1` into `A` at time `1`. -/
structure NDRPair (A : Set X) where
  /-- The control function, vanishing exactly on `A`. -/
  control : C(X, I)
  control_eq_zero_iff (x : X) : control x = 0 ↔ x ∈ A
  /-- The deformation of `X`, starting at the identity and fixing `A`. -/
  deformation : C(I × X, X)
  deformation_zero (x : X) : deformation (0, x) = x
  deformation_of_mem (t : I) {x : X} (hx : x ∈ A) : deformation (t, x) = x
  deformation_one_mem {x : X} (hx : control x < 1) : deformation (1, x) ∈ A

attribute [simp] NDRPair.control_eq_zero_iff NDRPair.deformation_zero NDRPair.deformation_of_mem

namespace NDRPair

/-- The subset of an NDR pair is closed, being the zero set of its control function. -/
protected theorem isClosed (N : NDRPair A) : IsClosed A := by
  convert (isClosed_singleton (x := (0 : I))).preimage N.control.continuous
  ext x
  exact (N.control_eq_zero_iff x).symm

/-- The time `t * min 1 (v / u)` at which the cylinder and product deformations run a deformation
with control value `u`: in the cylinder `v` is the height, and in the product it is the control
value of the other factor. -/
private noncomputable def prodTime (t u v : I) : I :=
  t * projIcc 0 1 zero_le_one ((v : ℝ) / u)

/-- The time of the deformation with control `u`, read off at the point `q`, is continuous where
`q` lies off the zero set of `u`. -/
private theorem continuousAt_prodTime {Z : Type*} [TopologicalSpace Z] (u : C(X, I))
    (hu : ∀ x, u x = 0 ↔ x ∈ A) {t v : Z → I} {q : Z → X} (ht : Continuous t) (hv : Continuous v)
    (hq : Continuous q) {z : Z} (hz : q z ∉ A) :
    ContinuousAt (fun z ↦ prodTime (t z) (u (q z)) (v z)) z :=
  ht.continuousAt.mul (u.continuousAt_projIcc_div_of_notMem hu hv hq hz)

variable (N : NDRPair A)

private theorem cylinderHeight_mem (w : I × I × X) :
    (w.2.1 : ℝ) - w.1 * min (w.2.1 : ℝ) (N.control w.2.2) ∈ I := by
  have h₁ : (w.1 : ℝ) * min (w.2.1 : ℝ) (N.control w.2.2) ≤ min (w.2.1 : ℝ) (N.control w.2.2) :=
    mul_le_of_le_one_left (le_min w.2.1.property.1 (N.control w.2.2).property.1) w.1.property.2
  have h₂ : 0 ≤ (w.1 : ℝ) * min (w.2.1 : ℝ) (N.control w.2.2) :=
    mul_nonneg w.1.property.1 (le_min w.2.1.property.1 (N.control w.2.2).property.1)
  constructor <;> linarith [min_le_left (w.2.1 : ℝ) (N.control w.2.2), w.2.1.property.2]

/-- The deformation of the cylinder `I × X` onto `{0} × X ∪ I × A`: at time `s` it sends
`(t, x)` to `(t - s * min t (u x), H (s * min 1 (t / u x), x))`. For `t > 0` the height is
`t * (1 - s * min 1 (u x / t))`. -/
noncomputable def cylinderDeformation : C(I × (I × X), I × X) where
  toFun w :=
    (⟨_, N.cylinderHeight_mem w⟩, N.deformation (prodTime w.1 (N.control w.2.2) w.2.1, w.2.2))
  continuous_toFun :=
    (Continuous.subtype_mk (by fun_prop) _).prodMk
      (N.deformation.continuous_apply_prodMk_of_fixed (fun t _ hx ↦ N.deformation_of_mem t hx)
        (by fun_prop) fun _ hw ↦ continuousAt_prodTime N.control N.control_eq_zero_iff
          continuous_fst (by fun_prop) (by fun_prop) hw)

@[simp]
theorem coe_cylinderDeformation_fst (s t : I) (x : X) :
    ((N.cylinderDeformation (s, t, x)).1 : ℝ) = t - s * min (t : ℝ) (N.control x) :=
  (rfl)

@[simp]
theorem cylinderDeformation_snd (s t : I) (x : X) :
    (N.cylinderDeformation (s, t, x)).2 =
      N.deformation (s * projIcc 0 1 zero_le_one ((t : ℝ) / N.control x), x) :=
  (rfl)

/-- The cylinder deformation fixes `{0} × X ∪ I × A` pointwise. -/
@[simp]
theorem cylinderDeformation_of_mem (s : I) {z : I × X} (hz : z ∈ cylinderExtensionDomain A) :
    N.cylinderDeformation (s, z) = z := by
  obtain ⟨t, x⟩ := z
  rcases mem_cylinderExtensionDomain_iff.1 hz with ht | hx
  · obtain rfl : t = 0 := ht
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [min_eq_left (N.control x).property.1]
    · simp
  · have hu : (N.control x : ℝ) = 0 := by rw [(N.control_eq_zero_iff x).2 hx, Icc.coe_zero]
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [hu, min_eq_right t.property.1]
    · rw [cylinderDeformation_snd, N.deformation_of_mem _ hx]

/-- At time `1` the cylinder deformation lands in `{0} × X ∪ I × A`. Where `t ≤ u x` it reaches
the bottom of the cylinder; otherwise `u x < t ≤ 1`, so `H (1, x)` lies in `A`. This includes
the corner case `u x = t = 1`, which reaches the bottom. -/
theorem cylinderDeformation_one_mem (z : I × X) :
    N.cylinderDeformation (1, z) ∈ cylinderExtensionDomain A := by
  obtain ⟨t, x⟩ := z
  rw [mem_cylinderExtensionDomain_iff]
  rcases le_or_gt (t : ℝ) (N.control x) with htu | hut
  · left
    ext
    simp [min_eq_left htu]
  · right
    rw [cylinderDeformation_snd]
    by_cases hx : x ∈ A
    · rw [N.deformation_of_mem _ hx]
      exact hx
    · have hpos : 0 < (N.control x : ℝ) :=
        (N.control x).property.1.lt_of_ne ((coe_ne_zero_iff_notMem N.control_eq_zero_iff x).2
            hx).symm
      have hproj : projIcc 0 1 zero_le_one ((t : ℝ) / N.control x) = 1 :=
        projIcc_eq_one.2 ((one_le_div hpos).2 hut.le)
      rw [hproj, one_mul]
      exact N.deformation_one_mem (Subtype.coe_lt_coe.1 (hut.trans_le t.property.2))

/-- The retraction of the cylinder `I × X` onto `{0} × X ∪ I × A`, the end of the cylinder
deformation. -/
noncomputable def cylinderRetraction : C(I × X, cylinderExtensionDomain A) :=
  ⟨fun z ↦ ⟨N.cylinderDeformation (1, z), N.cylinderDeformation_one_mem z⟩, by fun_prop⟩

/-- The cylinder retraction fixes the points of `{0} × X ∪ I × A`. -/
@[simp]
theorem cylinderRetraction_apply_coe (z : cylinderExtensionDomain A) :
    N.cylinderRetraction z = z :=
  Subtype.ext (N.cylinderDeformation_of_mem 1 z.property)

/-- The subset of an NDR pair has the homotopy extension property: the cylinder retracts onto
`{0} × X ∪ I × A`. -/
protected theorem hasHomotopyExtensionProperty (N : NDRPair A) :
    HasHomotopyExtensionProperty A :=
  hasHomotopyExtensionProperty_of_retraction (r := (ContinuousMap.subtypeVal _).comp
      N.cylinderRetraction) N.isClosed (fun z ↦ (N.cylinderRetraction z).property)
    fun z hz ↦ congrArg Subtype.val (N.cylinderRetraction_apply_coe ⟨z, hz⟩)

section Restrict

variable {Y : Set X} (hY : ∀ (t : I) (y : X), y ∈ Y → N.deformation (t, y) ∈ Y)

/-- **NDR data restricted to an invariant subspace.** If the deformation of NDR data for `A ⊆ X`
maps a subset `Y` into itself at all times, then the restrictions of the control function and of
the deformation to `Y` are NDR data for the trace `Y ∩ A` of `A` on `Y`. -/
def restrict : NDRPair ((↑) ⁻¹' A : Set Y) where
  control := N.control.comp (ContinuousMap.subtypeVal Y)
  control_eq_zero_iff y := N.control_eq_zero_iff y
  deformation := ⟨fun p ↦ ⟨N.deformation (p.1, p.2), hY p.1 p.2 p.2.property⟩, by fun_prop⟩
  deformation_zero y := Subtype.ext (N.deformation_zero y)
  deformation_of_mem t _ hy := Subtype.ext (N.deformation_of_mem t hy)
  deformation_one_mem hy := N.deformation_one_mem hy

end Restrict

section OfRetraction

variable (r : C(I × X, I × X))

variable {r} (hr : ∀ p, r p ∈ cylinderExtensionDomain A)
  (hr' : ∀ p ∈ cylinderExtensionDomain A, r p = p)
include hr'

include hr

end OfRetraction

section OfHomotopyRel

variable {U : Set X} {hAU : A ⊆ U} {r : C(U, A)}
  (D : (ContinuousMap.id U).HomotopyRel ((ContinuousMap.inclusion hAU).comp r) {x | ↑x ∈ A})
  (f : C(X, I))

variable (hf : ∀ x, f x = 0 ↔ x ∈ A) (hfU : ∀ x, f x < 1 → x ∈ U)

end OfHomotopyRel

section Prod

variable {Y : Type v} [TopologicalSpace Y] {B : Set Y} (M : NDRPair B)

end Prod

end NDRPair

end TauCeti
