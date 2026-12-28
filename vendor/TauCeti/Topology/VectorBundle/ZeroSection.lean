/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Topology/VectorBundle/ZeroSection.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
import TauCeti.Topology.FiberBundle.Countable
import TauCeti.Topology.FiberBundle.LocallyCompact

/-!
# The zero section and the zeros of a section

The zero section `Bundle.zeroSection F E : B → TotalSpace F E` of a bundle whose fibres have a
zero is injective (`Bundle.zeroSection_injective`). The image of a section `s` meets the image of
the zero section exactly over the zeros of `s` (`Bundle.range_mk_inter_range_zeroSection`): two
sections of a bundle meet only over the points where they agree. No topology or linear structure
is used for these.

The nonzero vectors form the complement of the zero section (`TauCeti.zeroSectionCompl`,
`TauCeti.zeroSectionCompl_eq_compl_range`). In a real topological vector bundle they form an open
set (`TauCeti.isOpen_zeroSectionCompl`), so a continuous section is nonzero on an open set
(`Continuous.isOpen_setOf_ne_zero`). The nonzero vectors are σ-compact when the base
and the model fibre are locally compact and second countable
(`TauCeti.isSigmaCompact_zeroSectionCompl`). The base and the fibres may lie in different
universes.

A fibrewise linear equivalence carrying one section to another, over an equivalence of subsets
containing all zeros of both sections, identifies their zero sets
(`TauCeti.sectionZeroEquivOfEquiv`, via `TauCeti.sectionZero_iff_of_fiberEquiv`).
-/

public section

open Bundle Set

namespace Bundle

variable {B F : Type*} {E : B → Type*} [∀ x, Zero (E x)]

end Bundle

namespace TauCeti

section Compl

variable {B : Type*} (F : Type*) (E : B → Type*) [∀ b, Zero (E b)]

/-- The complement `E₀` of the zero section in the total space of a bundle: its nonzero
vectors. -/
def zeroSectionCompl : Set (TotalSpace F E) :=
  {v | v.snd ≠ 0}

variable {F E} in
@[simp]
theorem mem_zeroSectionCompl {v : TotalSpace F E} : v ∈ zeroSectionCompl F E ↔ v.snd ≠ 0 :=
  Iff.rfl

end Compl

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The nonzero vectors of a real vector bundle form an open set. -/
theorem isOpen_zeroSectionCompl : IsOpen (zeroSectionCompl F E) := by
  refine isOpen_iff_forall_mem_open.2 fun v hv ↦ ?_
  let e := trivializationAt F E v.proj
  -- Over the base set of `e`, a vector is nonzero exactly when its coordinate in `F` is.
  have key (w : TotalSpace F E) (hw : w ∈ e.source) : (e w).2 ≠ 0 ↔ w.snd ≠ 0 := by
    rw [← e.continuousLinearEquivAt_apply' (R := ℝ) w hw]
    exact map_ne_zero_iff _ (e.continuousLinearEquivAt ℝ _ _).injective
  refine ⟨e.source ∩ e ⁻¹' (univ ×ˢ {0}ᶜ), fun w ⟨hw, hw'⟩ ↦
    mem_zeroSectionCompl.2 ((key w hw).1 hw'.2),
    e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_univ.prod isOpen_compl_singleton),
    FiberBundle.mem_trivializationAt_proj_source,
    mem_univ _, (key v FiberBundle.mem_trivializationAt_proj_source).2 (mem_zeroSectionCompl.1 hv)⟩

section SectionZeros

variable {M N : Type*} {E : M → Type*} {W : N → Type*}
  {U : Set M} {V : Set N} {s : ∀ x, E x} {t : ∀ x, W x}

variable [∀ x, Zero (E x)] [∀ x, Zero (W x)]
  (e : U ≃ V) (hst : ∀ x : U, t (e x).val = 0 ↔ s x.val = 0)
  (hU : ∀ x, s x = 0 → x ∈ U) (hV : ∀ x, t x = 0 → x ∈ V)

end SectionZeros

end TauCeti
