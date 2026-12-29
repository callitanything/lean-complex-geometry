/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Homotopy/Relative/Exact.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.AlgebraicTopology.Homotopy.Relative.Compression
public import TauCeti.Topology.Homotopy.Cube.Basic

/-!
# The exact homotopy sequence of a based pair

Let `X = (X, A, a₀)` be a based pair and let `n` be the cardinality of the index type `N`. This
file constructs the map `j : π_{n+1}(X, a₀) → π_{n+1}(X, A, a₀)` and proves that the sequence of
pointed sets

`π_{n+1}(A, a₀) → π_{n+1}(X, a₀) → π_{n+1}(X, A, a₀) → π_n(A, a₀) → π_n(X, a₀)`

is exact at its three middle terms, for every `N`. Here the first and last maps are induced by
the inclusion `A ↪ X`, and the third is `TauCeti.RelHomotopyGroup.boundary`. Exactness of a
sequence of pointed sets `f`, `g` means that the elements sent by `g` to the distinguished point
are exactly the image of `f`.

The absolute group `π_{n+1}(X, a₀)` is Mathlib's `HomotopyGroup (Option N) X a₀`, whose cube
`I^(Option N)` is the relative cube `I × I^N` with the coordinate `none` as the distinguished first
direction (`TauCeti.piOptionEquivProdHomeomorph`, `Cube.boundary_option_iff`). The map `j` regards
an absolute cube as a relative one.

Since `N` is arbitrary (and may be empty), the three statements cover every term of the long exact
sequence

`⋯ → π_{n+1}(X, A) → π_n(A) → π_n(X) → π_n(X, A) → ⋯ → π_1(X, A) → π_0(A) → π_0(X)`

of pointed sets. To chain two consecutive degrees, the group `π_n(X, a₀)` receiving the inclusion
from `π_n(A, a₀)` (modelled on `I^N`) is matched with the source of `j` (modelled on `I^(Option M)`
for an index type `M` with `Option M ≃ N`) by reindexing the cube along
`HomotopyGroup.congrEquiv`.

## Implementation notes

The three exactness proofs are the standard cube manipulations of Hatcher, *Algebraic Topology*,
Theorem 4.3.

* At `π_n(A)`: a relative cube is literally a null-homotopy in `X` of its face in `A`, and
  conversely.
* At `π_{n+1}(X, A)`: if the face of a relative cube `p` is null-homotopic in `A`, glue that
  null-homotopy in front of `p` along the distinguished direction. Shrinking the glued part gives
  a homotopy through relative cubes from `p` to a cube whose distinguished face is constant, that
  is, to an absolute cube.
* At `π_{n+1}(X)`: by the compression criterion
  (`TauCeti.RelGenLoop.exists_homotopicRel_of_homotopic_const`), an absolute cube that is
  trivial as a relative cube is homotopic, relative to the boundary, to a cube in `A`.

## Main declarations

* `TauCeti.RelGenLoop.ofGenLoop`, `TauCeti.RelHomotopyGroup.ofHomotopyGroup`: the map
  `π_{n+1}(X, a₀) → π_{n+1}(X, A, a₀)`, natural by `TauCeti.RelHomotopyGroup.map_ofHomotopyGroup`.
* `TauCeti.RelHomotopyGroup.mem_range_homotopyGroupMap_iff`: exactness at `π_{n+1}(X, a₀)`.
* `TauCeti.RelHomotopyGroup.mem_range_ofHomotopyGroup_iff`: exactness at `π_{n+1}(X, A, a₀)`.
* `TauCeti.RelHomotopyGroup.mem_range_boundary_iff`: exactness at `π_n(A, a₀)`.
* `TauCeti.RelHomotopyGroup.subsingleton_of_injective_of_surjective`: `π_{n+1}(X, A, a₀)` is
  trivial when `π_n(A, a₀) → π_n(X, a₀)` is injective and `π_{n+1}(A, a₀) → π_{n+1}(X, a₀)` is
  surjective, and `TauCeti.RelHomotopyGroup.subsingleton_of_subsingleton_homotopyGroup` in
  particular when `π_n(A, a₀)` and `π_{n+1}(X, a₀)` are trivial.
* `TauCeti.RelHomotopyGroup.surjective_ofHomotopyGroup_of_subsingleton`: every class of
  `π_{n+1}(X, A, a₀)` comes from `π_{n+1}(X, a₀)` when `π_n(A, a₀)` is trivial.
-/

public section

universe u v

open CategoryTheory Set
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

variable {N : Type v} {X Y : BasedTopPair.{u}}

namespace RelGenLoop

/-! ### Absolute cubes as relative cubes -/

/-- An absolute generalized loop `I^(Option N) → X` at the basepoint, regarded as a relative cube
`I × I^N → X` with the coordinate `none` as the distinguished first direction. Its face
`{0} × I^N` is constant at the basepoint. -/
def ofGenLoop (γ : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) : RelGenLoop N X :=
  mk ((γ : C(I^(Option N), X.pair.fst)).comp
      (piOptionEquivProdHomeomorph fun _ : Option N => I).symm.toContinuousMap)
    (fun _ => mem_range.2 ⟨X.basepoint, by
      simpa using (γ.property _ <| piOptionEquivProdHomeomorph_symm_mem_boundary <|
        Cube.mk_zero_mem_prodBoundary _).symm⟩)
    (fun _ _ h => by
      simpa using
        γ.property _ (piOptionEquivProdHomeomorph_symm_mem_boundary (Cube.mk_mem_prodBoundary h)))

@[simp]
theorem ofGenLoop_apply (γ : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) (y : I × (I^N)) :
    ofGenLoop γ y = γ ((piOptionEquivProdHomeomorph fun _ => I).symm y) := by
  rw [ofGenLoop, mk_apply]
  rfl

/-- A homotopy of absolute cubes relative to the boundary is a homotopy through relative cubes. -/
theorem Homotopic.ofGenLoop {γ δ : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)}
    (h : GenLoop.Homotopic γ δ) : Homotopic (ofGenLoop γ) (ofGenLoop δ) :=
  homotopic_iff.2 <| Nonempty.map (fun F =>
    { toFun y := F (y.1, (piOptionEquivProdHomeomorph fun _ => I).symm y.2)
      continuous_toFun := by fun_prop
      map_zero_left y := by simp
      map_one_left y := by simp
      prop' r := by
        have h₀ (t : I^N) :=
          piOptionEquivProdHomeomorph_symm_mem_boundary (Cube.mk_zero_mem_prodBoundary t)
        refine mem_iff.2
          ⟨fun t => ⟨X.basepoint, ((F.eq_fst r (h₀ t)).trans (γ.property _ (h₀ t))).symm⟩,
            fun s t h => ?_⟩
        have hb := piOptionEquivProdHomeomorph_symm_mem_boundary (Cube.mk_mem_prodBoundary h)
        exact (F.eq_fst r hb).trans (γ.property _ hb) }) h

/-! ### Exactness at `π_n(A)` -/

/-! ### Exactness at `π_{n+1}(X, A)` -/

section Glue

variable (p : RelGenLoop N X)
  (G : (boundary p : C(I^N, X.pair.snd)).HomotopyRel
    (GenLoop.const : Ω^ N X.pair.snd X.basepoint) (Cube.boundary N))

end Glue

/-! ### Exactness at `π_{n+1}(X)` -/

/-- If the relative cube of an absolute cube `γ` is homotopic through relative cubes to the
constant cube, then `γ` is homotopic relative to the boundary to a cube in `A`. -/
theorem exists_homotopic_map_of_homotopic_const
    {γ : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)}
    (h : Homotopic (ofGenLoop γ) const) :
    ∃ α : Ω^ (Option N) X.pair.snd X.basepoint,
      GenLoop.Homotopic γ (GenLoop.map X.pair.map.hom rfl α) := by
  obtain ⟨q, ⟨H⟩, hq⟩ := exists_homotopicRel_of_homotopic_const h
  let e : C(I^(Option N), I × (I^N)) :=
    (piOptionEquivProdHomeomorph fun _ : Option N => I).toContinuousMap
  have hb {y : I^(Option N)} (hy : y ∈ Cube.boundary (Option N)) : e y ∈ Cube.prodBoundary N :=
    piOptionEquivProdHomeomorph_mem_prodBoundary_iff.2 hy
  have hγ (y : I^(Option N)) : ofGenLoop γ (e y) = γ y := by
    rw [ofGenLoop_apply]
    exact congrArg γ (Homeomorph.symm_apply_apply _ y)
  refine ⟨⟨X.pair.liftSnd (q.comp e) fun y => hq _, fun y hy => ?_⟩, ⟨?_⟩⟩
  · rw [TopPair.liftSnd_apply_eq_iff, ContinuousMap.comp_apply, ← H.fst_eq_snd (hb hy), coe_coe,
      hγ]
    exact γ.property y hy
  · exact
      { toFun y := H (y.1, e y.2)
        continuous_toFun := by fun_prop
        map_zero_left y := by simpa using hγ y
        map_one_left y := by
          rw [H.apply_one, GenLoop.coe_coe, GenLoop.map_apply]
          exact (TopPair.map_liftSnd (X := X.pair) (q.comp e) _ y).symm
        prop' w y hy := by simpa [hγ] using H.eq_fst w (hb hy) }

end RelGenLoop

namespace RelHomotopyGroup

/-- The map `π_{n+1}(X, a₀) → π_{n+1}(X, A, a₀)` regarding an absolute cube as a relative cube,
where `π_{n+1}(X, a₀)` is modelled on the cube `I^(Option N)`. -/
def ofHomotopyGroup :
    HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint) → RelHomotopyGroup N X :=
  Quotient.lift (fun γ => mk (RelGenLoop.ofGenLoop γ)) fun _ _ h =>
    mk_eq_mk.2 (RelGenLoop.Homotopic.ofGenLoop h)

@[simp]
theorem ofHomotopyGroup_mk (γ : Ω^ (Option N) X.pair.fst (X.pair.map X.basepoint)) :
    ofHomotopyGroup (⟦γ⟧ : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint)) =
      mk (RelGenLoop.ofGenLoop γ) :=
  (rfl)

/-- The composite `π_{n+1}(A, a₀) → π_{n+1}(X, a₀) → π_{n+1}(X, A, a₀)` is trivial. -/
@[simp]
theorem ofHomotopyGroup_homotopyGroupMap
    (a : HomotopyGroup (Option N) X.pair.snd X.basepoint) :
    ofHomotopyGroup (HomotopyGroup.map X.pair.map.hom rfl a) =
      (default : RelHomotopyGroup N X) := by
  induction a using Quotient.inductionOn
  rw [HomotopyGroup.map_mk, ofHomotopyGroup_mk]
  exact mk_eq_default_of_mem_range _ fun y => by
    rw [RelGenLoop.ofGenLoop_apply, GenLoop.map_apply]
    exact mem_range_self _

/-- **Exactness at `π_{n+1}(X, a₀)`.** A class in `π_{n+1}(X, a₀)` comes from `π_{n+1}(A, a₀)`
exactly when it becomes trivial in `π_{n+1}(X, A, a₀)`. -/
theorem mem_range_homotopyGroupMap_iff
    {a : HomotopyGroup (Option N) X.pair.fst (X.pair.map X.basepoint)} :
    a ∈ range (HomotopyGroup.map X.pair.map.hom rfl) ↔
      ofHomotopyGroup a = (default : RelHomotopyGroup N X) := by
  refine ⟨fun ⟨b, hb⟩ => hb ▸ ofHomotopyGroup_homotopyGroupMap b, fun h => ?_⟩
  induction a using Quotient.inductionOn with | h γ => ?_
  rw [ofHomotopyGroup_mk, default_eq, mk_eq_mk] at h
  obtain ⟨α, hα⟩ := RelGenLoop.exists_homotopic_map_of_homotopic_const h
  exact ⟨⟦α⟧, (Quotient.sound hα).symm⟩

end RelHomotopyGroup

end TauCeti
