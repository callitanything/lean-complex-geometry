/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/AlgebraicTopology/Homotopy/Relative/Basic.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.CategoryTheory.Category.Pointed
public import TauCeti.Topology.Category.BasedTopPair
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# Relative homotopy sets of based pairs

Let `X` be a based pair `(X, A, a₀)`, with `A ↪ X` a topological pair and `a₀ ∈ A`. This file
defines the relative homotopy set `π_{n+1}(X, A, a₀)` in the cubical model that Mathlib uses for
`HomotopyGroup`, where `n` is the cardinality of an index type `N`.

A *relative cube* is a continuous map `p : I × I^N → X` that sends the face `{0} × I^N` into
`A`, and the rest of the boundary of the cube — the opposite face `{1} × I^N` and the sides
`I × ∂I^N` — to `a₀`. This is the classical description of relative homotopy classes as maps
`(I^{n+1}, ∂I^{n+1}, J^n) → (X, A, a₀)`; see Hatcher, *Algebraic Topology*, Section 4.1, where
the face mapped to `A` is also the one where the distinguished coordinate vanishes. Two relative
cubes are homotopic when they are joined by a homotopy through relative cubes, which is Mathlib's
`ContinuousMap.HomotopicWith` for the relative-cube predicate. Unlike homotopy of generalized
loops, such a homotopy is not stationary on the face `{0} × I^N`: it may move inside `A` there.

The resulting type `TauCeti.RelHomotopyGroup N X` is pointed by the class of the constant cube.
Its group structure in dimensions at least two is not constructed here; in particular nothing
here makes `π_2(X, A, a₀)` commutative.

A morphism of based pairs acts by postcomposition, functorially, giving the functor
`TauCeti.RelHomotopyGroup.functor N : BasedTopPair ⥤ Pointed`. Restricting a relative cube to
the face `{0} × I^N` gives a generalized loop in `A` based at `a₀`, and hence the boundary map
`π_{n+1}(X, A, a₀) → π_n(A, a₀)`, which is natural in the based pair. Finally, a relative cube
that lies entirely in `A` is trivial, by pushing it towards the face `{1} × I^N` (the easy half of
the compression criterion); in particular `π_{n+1}(X, X, x₀)` is trivial.

## Main declarations

* `TauCeti.RelGenLoop N X`: relative cubes `I × I^N → X` of the based pair `X`.
* `TauCeti.RelGenLoop.mk`: the relative cube given by a continuous map satisfying the face
  conditions.
* `TauCeti.RelGenLoop.Homotopic`: homotopy through relative cubes, characterised by
  `TauCeti.RelGenLoop.homotopic_iff`.
* `TauCeti.RelHomotopyGroup N X`: the relative homotopy set `π_{n+1}(X, A, a₀)`, with
  induced maps `TauCeti.RelHomotopyGroup.map` and the functor
  `TauCeti.RelHomotopyGroup.functor`.
* `TauCeti.RelHomotopyGroup.boundary`: the boundary map
  `π_{n+1}(X, A, a₀) → π_n(A, a₀)`, natural by `TauCeti.RelHomotopyGroup.boundary_map`.
* `TauCeti.RelHomotopyGroup.mk_eq_default_of_mem_range`: a relative cube with values in `A`
  represents the distinguished class.
-/

public section

universe u v

open CategoryTheory
open scoped unitInterval Topology Topology.Homotopy

namespace TauCeti

variable (N : Type v) (X : BasedTopPair.{u})

/-- The relative cubes of the based pair `X = (X, A, a₀)`: continuous maps `I × I^N → X` sending
the face `{0} × I^N` into `A`, and the face `{1} × I^N` and the sides `I × ∂I^N` to `a₀`. -/
def RelGenLoop : Set C(I × (I^N), X.pair.fst) :=
  {p | (∀ t, p (0, t) ∈ Set.range X.pair.map) ∧
    ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = X.pair.map X.basepoint}

namespace RelGenLoop

variable {N X} {Y Z : BasedTopPair.{u}}

theorem mem_iff {p : C(I × (I^N), X.pair.fst)} :
    p ∈ RelGenLoop N X ↔ (∀ t, p (0, t) ∈ Set.range X.pair.map) ∧
      ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = X.pair.map X.basepoint :=
  Iff.rfl

instance instFunLike : FunLike (RelGenLoop N X) (I × (I^N)) X.pair.fst where
  coe p := p.val
  coe_injective _ _ h := Subtype.ext (ContinuousMap.ext (congrFun h))

@[simp]
theorem coe_coe (p : RelGenLoop N X) : ⇑(p : C(I × (I^N), X.pair.fst)) = p :=
  rfl

/-- The relative cube given by a continuous map `I × I^N → X` that sends the face `{0} × I^N`
into the subspace, and the face `{1} × I^N` and the sides `I × ∂I^N` to the basepoint. -/
def mk (p : C(I × (I^N), X.pair.fst)) (h₀ : ∀ t, p (0, t) ∈ Set.range X.pair.map)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = X.pair.map X.basepoint) :
    RelGenLoop N X :=
  ⟨p, h₀, h₁⟩

@[simp]
theorem coe_mk (p : C(I × (I^N), X.pair.fst)) (h₀ : ∀ t, p (0, t) ∈ Set.range X.pair.map)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = X.pair.map X.basepoint) :
    (mk p h₀ h₁ : C(I × (I^N), X.pair.fst)) = p :=
  (rfl)

@[simp]
theorem mk_apply (p : C(I × (I^N), X.pair.fst)) (h₀ : ∀ t, p (0, t) ∈ Set.range X.pair.map)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = X.pair.map X.basepoint)
    (y : I × (I^N)) : mk p h₀ h₁ y = p y :=
  (rfl)

/-- A relative cube sends the face `{0} × I^N` into the subspace. -/
theorem apply_zero_mem_range (p : RelGenLoop N X) (t : I^N) :
    p (0, t) ∈ Set.range X.pair.map :=
  p.property.1 t

/-- A relative cube sends the face `{1} × I^N` to the basepoint. -/
@[simp]
theorem apply_one (p : RelGenLoop N X) (t : I^N) : p (1, t) = X.pair.map X.basepoint :=
  p.property.2 1 t (Or.inl rfl)

/-- A relative cube sends the sides `I × ∂I^N` to the basepoint. -/
theorem apply_of_mem_boundary (p : RelGenLoop N X) (s : I) {t : I^N}
    (ht : t ∈ Cube.boundary N) : p (s, t) = X.pair.map X.basepoint :=
  p.property.2 s t (Or.inr ht)

/-- The constant relative cube at the basepoint. -/
def const : RelGenLoop N X :=
  ⟨ContinuousMap.const _ (X.pair.map X.basepoint), fun _ => ⟨_, rfl⟩, fun _ _ _ => rfl⟩

@[simp]
theorem const_apply (y : I × (I^N)) : (const : RelGenLoop N X) y = X.pair.map X.basepoint :=
  (rfl)

/-! ### Homotopy through relative cubes -/

/-- Two relative cubes are homotopic if they are joined by a homotopy all of whose stages are
relative cubes. On the face `{0} × I^N` the homotopy may move inside the subspace. -/
def Homotopic (p q : RelGenLoop N X) : Prop :=
  ContinuousMap.HomotopicWith (p : C(I × (I^N), X.pair.fst)) q (· ∈ RelGenLoop N X)

/-- The characteristic property of `Homotopic`: a homotopy through relative cubes is a homotopy
of the underlying continuous maps all of whose stages are relative cubes. -/
theorem homotopic_iff {p q : RelGenLoop N X} :
    Homotopic p q ↔
      ContinuousMap.HomotopicWith (p : C(I × (I^N), X.pair.fst)) q (· ∈ RelGenLoop N X) :=
  Iff.rfl

namespace Homotopic

@[refl]
theorem refl (p : RelGenLoop N X) : Homotopic p p :=
  ContinuousMap.HomotopicWith.refl _ p.property

@[symm]
theorem symm ⦃p q : RelGenLoop N X⦄ (h : Homotopic p q) : Homotopic q p :=
  ContinuousMap.HomotopicWith.symm h

@[trans]
theorem trans ⦃p q r : RelGenLoop N X⦄ (h₀ : Homotopic p q) (h₁ : Homotopic q r) :
    Homotopic p r :=
  ContinuousMap.HomotopicWith.trans h₀ h₁

theorem equiv : Equivalence (@Homotopic N X) :=
  ⟨refl, (symm ·), (trans · ·)⟩

end Homotopic

/-- Homotopy through relative cubes, as a setoid. -/
instance setoid (N : Type v) (X : BasedTopPair.{u}) : Setoid (RelGenLoop N X) :=
  ⟨Homotopic, Homotopic.equiv⟩

/-! ### Functoriality -/

/-! ### The face in the subspace -/

/-- The restriction of a relative cube to the face `{0} × I^N`, as a generalized loop in the
subspace based at the basepoint. -/
noncomputable def boundary (p : RelGenLoop N X) : Ω^ N X.pair.snd X.basepoint :=
  ⟨X.pair.liftSnd ⟨fun t => p (0, t),
      (map_continuous (p : C(I × (I^N), X.pair.fst))).comp (Continuous.prodMk_right 0)⟩
      (apply_zero_mem_range p),
    fun t ht => by
      rw [TopPair.liftSnd_apply_eq_iff]
      exact apply_of_mem_boundary p 0 ht⟩

/-- A relative cube with all of its values in the subspace is homotopic, through relative cubes,
to the constant cube: push it towards the face `{1} × I^N`. -/
theorem homotopic_const_of_mem_range (p : RelGenLoop N X)
    (hp : ∀ y, p y ∈ Set.range X.pair.map) : Homotopic p const :=
  ⟨{ toFun y := p (max y.2.1 y.1, y.2.2)
     continuous_toFun := (map_continuous (p : C(I × (I^N), X.pair.fst))).comp (by fun_prop)
     map_zero_left y := by simp
     map_one_left y := by simp [max_eq_right unitInterval.le_one']
     prop' r := by
       refine ⟨fun t => hp _, fun s t h => ?_⟩
       rcases h with rfl | ht
       · simp [max_eq_left unitInterval.le_one']
       · exact apply_of_mem_boundary p _ ht }⟩

end RelGenLoop

/-- The relative homotopy set `π_{n+1}(X, A, a₀)` of a based pair `X = (X, A, a₀)`, where `n` is
the cardinality of `N`: relative cubes `I × I^N → X` up to homotopy through relative cubes. -/
def RelHomotopyGroup (N : Type v) (X : BasedTopPair.{u}) : Type (max u v) :=
  Quotient (RelGenLoop.setoid N X)

namespace RelHomotopyGroup

variable {N X} {Y Z : BasedTopPair.{u}}

/-- The class of a relative cube. -/
def mk (p : RelGenLoop N X) : RelHomotopyGroup N X :=
  Quotient.mk _ p

theorem mk_surjective : Function.Surjective (mk : RelGenLoop N X → RelHomotopyGroup N X) :=
  Quotient.mk_surjective

theorem mk_eq_mk {p q : RelGenLoop N X} : mk p = mk q ↔ RelGenLoop.Homotopic p q :=
  Quotient.eq

/-- The relative homotopy set is pointed by the class of the constant cube. -/
instance : Inhabited (RelHomotopyGroup N X) :=
  ⟨mk RelGenLoop.const⟩

theorem default_eq : (default : RelHomotopyGroup N X) = mk RelGenLoop.const :=
  (rfl)

/-- A relative cube with all of its values in the subspace represents the distinguished class. -/
theorem mk_eq_default_of_mem_range (p : RelGenLoop N X)
    (hp : ∀ y, p y ∈ Set.range X.pair.map) : mk p = default :=
  mk_eq_mk.2 (RelGenLoop.homotopic_const_of_mem_range p hp)

end RelHomotopyGroup

end TauCeti
