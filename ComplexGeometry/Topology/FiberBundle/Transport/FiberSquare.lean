module

import ComplexGeometry.Topology.Map.LocalHomeomorphism.CoverPullback
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Fibers under base change along a continuous map
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

/-- The fiber product of the base change map and the original projection, in that order. -/
abbrev FiberSquare {X B C : Type} (p : X → B) (q : C → B) :=
  {z : C × X // q z.1 = p z.2}

namespace FiberSquare

variable {X B C : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]
  {p : X → B} {q : C → B}

def base (p : X → B) (q : C → B) : C(FiberSquare p q,C) :=
  ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtypeVal⟩

def total (p : X → B) (q : C → B) : C(FiberSquare p q,X) :=
  ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtypeVal⟩

omit [TopologicalSpace B] in
theorem commutes (p : X → B) (q : C → B) :
    q ∘ base p q = p ∘ total p q := funext fun z ↦ z.property

theorem compactSpace [CompactSpace X] [CompactSpace C] [T2Space B]
    (hp : Continuous p) (hq : Continuous q) : CompactSpace (FiberSquare p q) :=
  isCompact_iff_compactSpace.mp (isClosed_eq (hq.comp continuous_fst) (hp.comp continuous_snd)).isCompact

/-- Changing base along a covering map induces a covering of the original total space. -/
theorem isCoveringMap_total (hp : Continuous p) (hq : IsCoveringMap q) :
    IsCoveringMap (total p q) := isCoveringMap_pullback hq hp

/-- The projection identifies the fiber above a new base point with the old fiber. -/
def fiberAt (p : X → B) {a : C} {b : B} (h : q a = b) :
    ↥(base p q ⁻¹' {a}) ≃ₜ ↥(p ⁻¹' {b}) where
  toFun z := ⟨z.val.val.2,z.val.property.symm.trans
    ((congrArg q (show z.val.val.1 = a from z.property)).trans h)⟩
  invFun x := ⟨⟨(a,x.val),h.trans (show p x.val = b from x.property).symm⟩,rfl⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext
    (show z.val.val.1 = a from z.property).symm rfl))
  right_inv _ := rfl
  continuous_toFun := ((continuous_snd.comp continuous_subtypeVal).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _).subtype_mk _

omit [TopologicalSpace B] in
theorem surjective_base (hs : Surjective p) (q : C → B) : Surjective (base p q) := by
  intro a
  obtain ⟨x,hx⟩ := hs (q a)
  exact ⟨⟨(a,x),hx.symm⟩,rfl⟩

omit [TopologicalSpace B] in
theorem preconnected_base (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (q : C → B) (a : C) :
    IsPreconnected (base p q ⁻¹' {a}) := by
  let := isPreconnected_iff_preconnectedSpace.mp (hc (q a))
  rw [isPreconnected_iff_preconnectedSpace,preconnectedSpace_iff_univ,
    ← (fiberAt p (q := q) (a := a) rfl).symm.surjective.range_eq]
  exact isPreconnected_range (fiberAt p (q := q) (a := a) rfl).symm.continuous

end FiberSquare

end ComplexGeometry
