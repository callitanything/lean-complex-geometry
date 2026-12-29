/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Singular/Cubical/Coefficients.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Normalized

/-!
# Change of coefficients for cubical chains

A ring homomorphism `φ : R →+* S` applies coefficientwise to unnormalized cubical chains, giving a
`φ`-semilinear map `TauCeti.CubicalChain.mapRingHom` that preserves degenerate chains and commutes
with boundaries, continuous push-forwards, and dimension casts. Passing to quotients modulo
degenerate chains yields the induced `φ`-semilinear map `TauCeti.NormalizedCubicalChain.mapRingHom`
on normalized cubical chains, and a ring isomorphism `e : R ≃+* S` induces a semilinear equivalence
`TauCeti.NormalizedCubicalChain.ringEquiv` in any universe of spaces and rings. On `0`-chains, read
as formal combinations of points, change of coefficients applies `φ` to the coefficient of each
point (`TauCeti.NormalizedCubicalChain.zeroEquiv_mapRingHom`).

Because `TauCeti.NormalizedCubicalChain X R n` decouples the universe of the space `X` from the
universe of the coefficient ring `R`, applying `NormalizedCubicalChain.ringEquiv` to
`ULift.ringEquiv : ULift.{u} R ≃+* R` relates normalized cubical chains of `X : Type u` over
`ULift.{u} R` (the carrier of `TauCeti.normalizedCubicalChainComplex (ULift.{u} R)`) to normalized
cubical chains of `X` over `R`.

## Main definitions

* `TauCeti.CubicalChain.mapRingHom`: change of coefficients on unnormalized cubical chains along a
  semiring homomorphism.
* `TauCeti.CubicalChain.ringEquiv`: semilinear equivalence of unnormalized cubical chains induced by
  a semiring isomorphism.
* `TauCeti.NormalizedCubicalChain.mapRingHom`: change of coefficients on normalized cubical chains
  along a ring homomorphism.
* `TauCeti.NormalizedCubicalChain.ringEquiv`: semilinear equivalence of normalized cubical chains
  induced by a ring isomorphism.

## References

* W. S. Massey, *Singular Homology Theory*, GTM 70, Springer, 1980, Chapter II.
-/

public section

noncomputable section

open Finsupp

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace CubicalChain

section Semiring

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

variable (X) in
/-- Change of coefficients on unnormalized cubical chains along a semiring homomorphism
`φ : R →+* S`. -/
def mapRingHom (φ : R →+* S) (n : ℕ) :
    CubicalChain X R n →ₛₗ[φ] CubicalChain X S n :=
  Finsupp.mapRange.linearMap φ.toSemilinearMap

/-- `CubicalChain.mapRingHom` acts by applying `φ` to the coefficient of each singular cube. -/
@[simp]
theorem mapRingHom_apply (φ : R →+* S) {n : ℕ} (g : CubicalChain X R n) (c : SingularCube X n) :
    mapRingHom X φ n g c = φ (g c) := by
  simp [mapRingHom]

/-- `CubicalChain.mapRingHom` sends a single cube with coefficient `a` to one with `φ a`. -/
@[simp]
theorem mapRingHom_single (φ : R →+* S) {n : ℕ} (c : SingularCube X n) (a : R) :
    mapRingHom X φ n (single c a) = single c (φ a) := by
  simp [mapRingHom]

/-- Change of coefficients preserves degenerate unnormalized chains. -/
theorem mapRingHom_mem_degenerate (φ : R →+* S) {n : ℕ} {g : CubicalChain X R n}
    (hg : g ∈ degenerate X R n) : mapRingHom X φ n g ∈ degenerate X S n := by
  rw [mem_degenerate_iff] at hg ⊢
  intro c hc
  rw [mapRingHom_apply, hg c hc, map_zero]

end Semiring

section Ring

variable {R S : Type*} [Ring R] [Ring S]

/-- Change of coefficients commutes with the cubical boundary operator. -/
theorem mapRingHom_boundary (φ : R →+* S) {n : ℕ} (g : CubicalChain X R (n + 1)) :
    mapRingHom X φ n (boundary X R R n g) = boundary X S S n (mapRingHom X φ (n + 1) g) := by
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single c r =>
    simp only [boundary_single, mapRingHom_single, map_sum, map_zsmul, map_sub]

end Ring

end CubicalChain

namespace NormalizedCubicalChain

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

variable (X) in
/-- Change of coefficients on normalized cubical chains along a ring homomorphism `φ : R →+* S`. -/
def mapRingHom (φ : R →+* S) (n : ℕ) :
    NormalizedCubicalChain X R n →ₛₗ[φ] NormalizedCubicalChain X S n :=
  Submodule.mapQ _ _ (CubicalChain.mapRingHom X φ n)
    fun _ hg ↦ CubicalChain.mapRingHom_mem_degenerate φ hg

/-- `NormalizedCubicalChain.mapRingHom` lifts `CubicalChain.mapRingHom` on quotient classes. -/
@[simp]
theorem mapRingHom_mk (φ : R →+* S) {n : ℕ} (g : CubicalChain X R n) :
    mapRingHom X φ n (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (CubicalChain.mapRingHom X φ n g) :=
  Submodule.mapQ_apply _ _ _ g

/-- Change of coefficients sends the fundamental chain of a singular cube to itself over `S`. -/
@[simp]
theorem mapRingHom_ofCube (φ : R →+* S) {n : ℕ} (c : SingularCube X n) :
    mapRingHom X φ n (ofCube X R c) = ofCube X S c := by
  rw [ofCube_def, ofCube_def, mapRingHom_mk, CubicalChain.mapRingHom_single, map_one]

/-- Change of coefficients on normalized cubical chains commutes with the boundary operator. -/
theorem mapRingHom_boundary (φ : R →+* S) {n : ℕ} (g : NormalizedCubicalChain X R (n + 1)) :
    mapRingHom X φ n (boundary X R n g) = boundary X S n (mapRingHom X φ (n + 1) g) := by
  induction g using Submodule.Quotient.induction_on with
  | H g =>
    rw [boundary_mk, mapRingHom_mk, mapRingHom_mk, boundary_mk, CubicalChain.mapRingHom_boundary]

/-- Change of coefficients carries the `R`-span of a set of cubes into its `S`-span. -/
theorem mapRingHom_mem_span_ofCube (φ : R →+* S) {n : ℕ} {A : Set (SingularCube X n)}
    {g : NormalizedCubicalChain X R n} (hg : g ∈ Submodule.span R (ofCube X R '' A)) :
    mapRingHom X φ n g ∈ Submodule.span S (ofCube X S '' A) :=
  ((Submodule.image_span_subset (mapRingHom X φ n) (ofCube X R '' A)
    (Submodule.span S (ofCube X S '' A))).2 <| by
      rintro _ ⟨c, hc, rfl⟩
      rw [mapRingHom_ofCube]
      exact Submodule.subset_span ⟨c, hc, rfl⟩) ⟨g, hg, rfl⟩

end NormalizedCubicalChain

end TauCeti

end
