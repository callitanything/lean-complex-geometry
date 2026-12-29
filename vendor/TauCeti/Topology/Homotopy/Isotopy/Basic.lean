/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/Homotopy/Isotopy/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Maps.Basic
import TauCeti.Data.Set.Function

/-!
# Isotopy and ambient isotopy

An *isotopy* between two continuous maps is a homotopy whose every time slice is a topological
embedding, and an *ambient isotopy* of a space `Y` is a
homotopy from the identity of `Y` whose level-preserving total map `I × Y → I × Y` is a
homeomorphism. Both notions are defined here for arbitrary topological spaces. `Isotopy`
deliberately uses the slice-wise, homotopy-through-embeddings convention.
Burde--Zieschang, *Knots*, Chapter 1, Definition 1.1 instead requires the associated
level-preserving map `I × X → I × Y` to be an embedding. The two conditions agree when `X` is
compact and `Y` is Hausdorff, but the slice-wise condition is weaker for the arbitrary spaces
allowed here. `AmbientIsotopy` follows their Definition 1.2, generalized to this continuous
topological setting. The non-ambient relation is a general point-set notion of isotopy; knot
equivalence should use ambient isotopy instead (see the warning below).

## A warning: non-ambient isotopy is degenerate for knots

The non-ambient relation `Isotopy`/`Isotopic` is *not* the right equivalence for classical knot
theory. It records a moving embedded image, but it need not extend to a motion of the ambient
space and therefore need not preserve knot complements. *Ambient* isotopy is the relation with
knot-theoretic content: an ambient isotopy induces a homeomorphism of complements, so knot
invariants must be built on `AmbientIsotopy` and the `AmbientIsotopic` equivalence from
`TauCeti.Topology.Homotopy.AmbientIsotopic.Basic`, not on `Isotopy`/`Isotopic`. See
Burde--Zieschang, *Knots*, Chapter 1 §A, where ambient isotopy (Definition 1.2) is introduced
after their stronger level-preserving notion of non-ambient isotopy (Definition 1.1).

## Main definitions

* `TauCeti.Isotopy f₀ f₁`: a homotopy from `f₀` to `f₁` through topological embeddings.
* `TauCeti.Isotopic f₀ f₁`: the proposition that such an isotopy exists. This is the reusable
  general non-ambient relation; knot equivalence should instead use `AmbientIsotopic` from
  `TauCeti.Topology.Homotopy.AmbientIsotopic.Basic`.
* `TauCeti.AmbientIsotopy Y`: a homotopy of `Y` from the identity whose total
  level-preserving map is a homeomorphism.
* `TauCeti.AmbientIsotopy.toHomotopy`: an ambient isotopy as a homotopy from the identity to
  its final map.
* `TauCeti.AmbientIsotopy.reparamHomeomorph`: the level-preserving self-homeomorphism
  `(y, s) ↦ (Φ (ρ s, y), s)` of `Y × T` obtained by reparametrising an ambient isotopy along a
  continuous map `ρ : T → I`.
* `TauCeti.AmbientIsotopy.trans` / `TauCeti.AmbientIsotopy.symm`: the composition and inverse of
  ambient isotopies, the closure operations that make ambient isotopy an equivalence relation.
* `TauCeti.Isotopy.totalMap`: the level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))` of an
  isotopy `F` starting at a homeomorphism `f₀`.
* `TauCeti.AmbientIsotopy.ofIsotopy`: the ambient isotopy induced by an isotopy starting at a
  homeomorphism whose total map is a homeomorphism.

## Main results

* `TauCeti.Isotopy.isEmbedding_left` / `isEmbedding_right`: the endpoints of an isotopy are
  embeddings.
* `TauCeti.Isotopic.refl` / `TauCeti.Isotopic.symm` / `TauCeti.Isotopic.trans`: isotopy is
  reflexive on embeddings, symmetric, and transitive.
* `TauCeti.Isotopic.homotopic`: isotopic maps are homotopic.
* `TauCeti.AmbientIsotopy.isotopy` / `TauCeti.AmbientIsotopy.isotopic`: an ambient isotopy
  carries any embedding `f` to the isotopic embedding `Φ.final ∘ f`. This is the "ambient
  isotopy implies isotopy" direction.
* `TauCeti.AmbientIsotopy.final_trans` / `TauCeti.AmbientIsotopy.symm_final_final` /
  `TauCeti.AmbientIsotopy.final_symm_final`: the final maps of the composite and inverse ambient
  isotopies, and that the inverse final map undoes the original on both sides.
* `TauCeti.AmbientIsotopy.symm_final_of_final`: if `Φ_1 ∘ φ = ψ`, then `Φ⁻¹_1 ∘ ψ = φ`.
* `TauCeti.AmbientIsotopy.symm_apply_apply_slice` /
  `TauCeti.AmbientIsotopy.apply_symm_apply_slice`: at every time `t`, the slices of an ambient
  isotopy and of its inverse undo each other on both sides.
* `TauCeti.AmbientIsotopy.symm_apply_eq_self_iff`: the inverse ambient isotopy fixes exactly
  the points the original fixes at the same time.
* `TauCeti.AmbientIsotopy.eqOn_id_trans` / `TauCeti.AmbientIsotopy.eqOn_id_symm`: support bounds
  are preserved by composition and inversion.
* `TauCeti.AmbientIsotopy.mapsTo_final_of_forall_notMem`: an ambient isotopy whose final map
  fixes everything outside `K ⊆ W` maps `W` into itself at the final time.
* `TauCeti.Isotopy.isHomeomorph_totalMap_of_compactSpace`: the level-preserving total map of an
  isotopy starting at a homeomorphism onto a compact Hausdorff space, with onto slices, is a
  homeomorphism.
-/

public section

namespace TauCeti

open unitInterval ContinuousMap Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An **isotopy** between `f₀ f₁ : C(X, Y)` is a homotopy for which every time slice
`x ↦ F(t, x)` is a topological embedding.

As an equivalence this non-ambient relation is too coarse for classical knot theory: it need not
extend to a motion of the ambient space and therefore need not preserve knot complements. Use
`AmbientIsotopy`/`AmbientIsotopic` for knot equivalence; see the module docstring and the
comparison with the Burde--Zieschang definition there. -/
abbrev Isotopy (f₀ f₁ : C(X, Y)) : Type _ :=
  HomotopyWith f₀ f₁ fun g : C(X, Y) => IsEmbedding g

namespace Isotopy

variable {f₀ f₁ : C(X, Y)}

end Isotopy

namespace Isotopic

variable {f₀ f₁ : C(X, Y)}

end Isotopic

/-- An **ambient isotopy** of `Y` is a homotopy from the identity map of `Y` whose
level-preserving total map is a homeomorphism. The time-`1` map `Φ.final` is the resulting
homeomorphism. -/
structure AmbientIsotopy (Y : Type*) [TopologicalSpace Y] extends C(I × Y, Y) where
  /-- the level-preserving total map of the ambient isotopy is a homeomorphism -/
  isHomeomorph_total' : IsHomeomorph fun p : I × Y => (p.1, toFun p)
  /-- the ambient isotopy starts at the identity of `Y` -/
  map_zero_left' : ∀ y, toFun (0, y) = y

namespace AmbientIsotopy

variable (Φ : AmbientIsotopy Y)

/-- The level-preserving total map of an ambient isotopy. -/
def totalMap : C(I × Y, I × Y) :=
  ⟨fun p => (p.1, Φ.toContinuousMap p), by fun_prop⟩

@[simp]
theorem totalMap_apply (p : I × Y) : Φ.totalMap p = (p.1, Φ.toContinuousMap p) := (rfl)

/-- The level-preserving total map of an ambient isotopy is a homeomorphism. -/
theorem isHomeomorph_total : IsHomeomorph Φ.totalMap :=
  Φ.isHomeomorph_total'

/-- Every time-slice of an ambient isotopy is a self-homeomorphism of `Y`. -/
theorem isHomeomorph_apply (t : I) : IsHomeomorph fun y => Φ.toContinuousMap (t, y) := by
  -- the slice followed by `y ↦ (t, y)` is the total map restricted to the time-`t` fiber
  refine isHomeomorph_iff_isEmbedding_surjective.2 ⟨IsEmbedding.of_comp (by fun_prop)
    (by fun_prop : Continuous fun y : Y => (t, y))
    (Φ.isHomeomorph_total.isEmbedding.comp (isEmbedding_prodMkRight t)), fun y => ?_⟩
  obtain ⟨⟨s, z⟩, hp⟩ := Φ.isHomeomorph_total.surjective (t, y)
  simp only [totalMap_apply, Prod.mk.injEq] at hp
  exact ⟨z, hp.1 ▸ hp.2⟩

/-- The ambient isotopy starts at the identity of `Y`. -/
@[simp]
theorem map_zero_left (y : Y) : Φ.toContinuousMap (0, y) = y :=
  Φ.map_zero_left' y

/-- The time-`1` homeomorphism produced by an ambient isotopy, as a continuous map. -/
def final : C(Y, Y) := ⟨fun y => Φ.toContinuousMap (1, y), by fun_prop⟩

@[simp]
theorem final_apply (y : Y) : Φ.final y = Φ.toContinuousMap (1, y) := (rfl)

/-- The final map produced by an ambient isotopy is a homeomorphism. -/
theorem isHomeomorph_final : IsHomeomorph Φ.final :=
  Φ.isHomeomorph_apply 1

/-- The time-`t` self-homeomorphism bundled as a `Homeomorph`. -/
noncomputable def homeomorph (t : I) : Y ≃ₜ Y :=
  IsHomeomorph.homeomorph (fun y => Φ.toContinuousMap (t, y)) (Φ.isHomeomorph_apply t)

/-- The time-`1` homeomorphism produced by an ambient isotopy. -/
noncomputable def finalHomeomorph : Y ≃ₜ Y :=
  Φ.homeomorph 1

@[simp]
theorem finalHomeomorph_apply (y : Y) : Φ.finalHomeomorph y = Φ.final y :=
  (rfl)

/-- An ambient isotopy is a homotopy from the identity of `Y` to its final map. -/
def toHomotopy : (ContinuousMap.id Y).Homotopy Φ.final where
  toContinuousMap := Φ.toContinuousMap
  map_zero_left := Φ.map_zero_left
  map_one_left _ := rfl

/-- The constant ambient isotopy at the identity. -/
def refl (Y : Type*) [TopologicalSpace Y] : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => p.2, by fun_prop⟩
  isHomeomorph_total' := .id
  map_zero_left' _ := rfl

@[simp]
theorem refl_apply (p : I × Y) : (refl Y).toContinuousMap p = p.2 := (rfl)

/-- The level-preserving total map of an ambient isotopy, bundled as a self-homeomorphism of
`I × Y`. -/
noncomputable def totalHomeomorph : (I × Y) ≃ₜ (I × Y) :=
  IsHomeomorph.homeomorph Φ.totalMap Φ.isHomeomorph_total

@[simp]
theorem totalHomeomorph_apply (p : I × Y) :
    Φ.totalHomeomorph p = (p.1, Φ.toContinuousMap p) := (rfl)

/-- The inverse total homeomorphism preserves the time coordinate. -/
@[simp]
theorem totalHomeomorph_symm_fst (p : I × Y) : (Φ.totalHomeomorph.symm p).1 = p.1 := by
  simpa only [totalHomeomorph_apply] using congrArg Prod.fst (Φ.totalHomeomorph.apply_symm_apply p)

/-- **Composition of ambient isotopies**: follow `Φ_t` then `Ψ_t` at each time `t`. -/
def trans (Ψ : AmbientIsotopy Y) : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => Ψ.toContinuousMap (p.1, Φ.toContinuousMap p), by fun_prop⟩
  isHomeomorph_total' := by
    convert Ψ.isHomeomorph_total.comp Φ.isHomeomorph_total using 1
    ext p <;> simp
  map_zero_left' y := by
    -- the composite's `toFun` at time `0` is `Ψ (0, Φ (0, y))`, which both factors fix.
    simp

@[simp]
theorem trans_apply (Ψ : AmbientIsotopy Y) (p : I × Y) :
    (Φ.trans Ψ).toContinuousMap p = Ψ.toContinuousMap (p.1, Φ.toContinuousMap p) := (rfl)

/-- If two ambient isotopies are the identity outside `K` and outside `L` at every time,
their pointwise composite is the identity outside `K ∪ L` at every time. -/
theorem eqOn_id_trans {Φ Ψ : AmbientIsotopy Y} {K L : Set Y}
    (hΦ : ∀ t, Set.EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id Kᶜ)
    (hΨ : ∀ t, Set.EqOn (fun x ↦ Ψ.toContinuousMap (t, x)) id Lᶜ) (t : I) :
    Set.EqOn (fun x ↦ (Φ.trans Ψ).toContinuousMap (t, x)) id (K ∪ L)ᶜ := by
  intro x hx
  rw [Set.compl_union] at hx
  simp only [trans_apply, hΦ t hx.1, id_eq]
  exact hΨ t hx.2

/-- The final map of the composite ambient isotopy `Φ.trans Ψ` is the composition of the final
maps of `Φ` and `Ψ`: at the endpoint it is `Ψ.final ∘ Φ.final`. -/
@[simp 1100]
theorem final_trans (Ψ : AmbientIsotopy Y) (y : Y) :
    (Φ.trans Ψ).final y = Ψ.final (Φ.final y) := by
  simp only [final_apply, trans_apply]

/-- **Inverse of an ambient isotopy**: undo `Φ_t` at each time `t`. -/
noncomputable def symm : AmbientIsotopy Y where
  toContinuousMap := ⟨fun p => (Φ.totalHomeomorph.symm p).2, by fun_prop⟩
  isHomeomorph_total' := by
    convert Φ.totalHomeomorph.symm.isHomeomorph using 1
    ext p <;> simp
  map_zero_left' y := congrArg Prod.snd <|
    Φ.totalHomeomorph.symm_apply_eq.2 (by simp : ((0 : I), y) = Φ.totalHomeomorph (0, y))

@[simp]
theorem symm_apply (p : I × Y) :
    Φ.symm.toContinuousMap p = (Φ.totalHomeomorph.symm p).2 := (rfl)

/-- The inverse ambient isotopy undoes the original at every time `t`. -/
@[simp↓ 1100]
theorem symm_apply_apply_slice (t : I) (y : Y) :
    Φ.symm.toContinuousMap (t, Φ.toContinuousMap (t, y)) = y := by
  rw [symm_apply, Φ.totalHomeomorph.symm_apply_eq.2 (Φ.totalHomeomorph_apply (t, y)).symm]

/-- The original ambient isotopy undoes its inverse at every time `t`. -/
@[simp↓ 1100]
theorem apply_symm_apply_slice (t : I) (y : Y) :
    Φ.toContinuousMap (t, Φ.symm.toContinuousMap (t, y)) = y := by
  obtain ⟨z, rfl⟩ := (Φ.isHomeomorph_apply t).surjective y
  simp only [symm_apply_apply_slice]

/-- A point is fixed by the inverse ambient isotopy at time `t` exactly when it is fixed by the
original ambient isotopy at time `t`. -/
theorem symm_apply_eq_self_iff {t : I} {y : Y} :
    Φ.symm.toContinuousMap (t, y) = y ↔ Φ.toContinuousMap (t, y) = y := by
  constructor
  · intro h
    conv_lhs => rw [← h]
    exact Φ.apply_symm_apply_slice t y
  · intro h
    conv_lhs => rw [← h]
    exact Φ.symm_apply_apply_slice t y

/-- If an ambient isotopy is the identity outside `K` at every time, so is its inverse. -/
theorem eqOn_id_symm {Φ : AmbientIsotopy Y} {K : Set Y}
    (hΦ : ∀ t, Set.EqOn (fun x ↦ Φ.toContinuousMap (t, x)) id Kᶜ) (t : I) :
    Set.EqOn (fun x ↦ Φ.symm.toContinuousMap (t, x)) id Kᶜ :=
  fun _ hx ↦ Φ.symm_apply_eq_self_iff.2 (hΦ t hx)

/-- The inverse ambient isotopy undoes the original: its final map is a left inverse of the
original final map. -/
@[simp↓ 1100]
theorem symm_final_final (y : Y) : Φ.symm.final (Φ.final y) = y := by
  simp only [final_apply, symm_apply_apply_slice]

/-- An ambient isotopy whose final map fixes every point outside `K ⊆ W` maps `W` into itself
at the final time. -/
theorem mapsTo_final_of_forall_notMem {Φ : AmbientIsotopy Y} {K W : Set Y} (hKW : K ⊆ W)
    (hΦK : ∀ x, x ∉ K → Φ.final x = x) : Set.MapsTo Φ.final W W := by
  intro x hx
  exact (Φ.isHomeomorph_final.injective.apply_mem_iff_of_eq_self hΦK hKW x).2 hx

end AmbientIsotopy

/-! ### Isotopies starting at a homeomorphism -/

section OfHomeomorph

open Function

variable (f₀ : X ≃ₜ Y) {f₁ : C(X, Y)} (F : Isotopy f₀.toContinuousMap f₁)

namespace Isotopy

/-- The level-preserving total map `(t, y) ↦ (t, F (t, f₀⁻¹ y))` of an isotopy starting at a
homeomorphism `f₀`. -/
def totalMap : C(I × Y, I × Y) where
  toFun p := (p.1, F (p.1, f₀.symm p.2))
  continuous_toFun := continuous_fst.prodMk (F.continuous.comp (by fun_prop))

end Isotopy

namespace AmbientIsotopy

variable (htotal : IsHomeomorph (F.totalMap f₀))

end AmbientIsotopy

end OfHomeomorph

end TauCeti
