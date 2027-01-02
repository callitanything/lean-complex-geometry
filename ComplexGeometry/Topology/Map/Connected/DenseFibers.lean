module

public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Connected fibers over a dense set of values

Connectedness of open inverse images only uses openness, continuity
and surjectivity. To pass to an individual fiber we use properness.
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

/-- A connected open has connected inverse image. -/
theorem isConnected_preimage_of_dense_fibers (hp : Continuous p)
    (ho : IsOpenMap p) (hs : Surjective p)
    (hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})})
    {U : Set B} (hu : IsOpen U) (hc : IsConnected U) :
    IsConnected (p ⁻¹' U) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := hc.nonempty
    obtain ⟨x, rfl⟩ := hs b
    exact ⟨x, hb⟩
  · intro A C hA hC hcover ⟨x, hxU, hxA⟩ ⟨y, hyU, hyC⟩
    let P : Set X := p ⁻¹' U
    have hP : IsOpen P := hu.preimage hp
    let V := p '' (P ∩ A)
    let W := p '' (P ∩ C)
    have hV : IsOpen V := ho _ (hP.inter hA)
    have hW : IsOpen W := ho _ (hP.inter hC)
    have hcov : U ⊆ V ∪ W := by
      intro b hb
      obtain ⟨z, hz⟩ := hs b
      have hzU : z ∈ P := by change p z ∈ U; rw [hz]; exact hb
      rcases hcover hzU with hzA | hzC
      · exact Or.inl ⟨z, ⟨hzU, hzA⟩, hz⟩
      · exact Or.inr ⟨z, ⟨hzU, hzC⟩, hz⟩
    have hVU : (U ∩ V).Nonempty := ⟨p x, hxU, x, ⟨hxU, hxA⟩, rfl⟩
    have hWU : (U ∩ W).Nonempty := ⟨p y, hyU, y, ⟨hyU, hyC⟩, rfl⟩
    obtain ⟨b, hbU, hbV, hbW⟩ := hc.isPreconnected V W hV hW hcov hVU hWU
    obtain ⟨c, hcVW, hcReg⟩ := hd.inter_open_nonempty _ (hV.inter hW) ⟨b, hbV, hbW⟩
    obtain ⟨x', ⟨hx'U, hx'A⟩, hx'c⟩ := hcVW.1
    obtain ⟨y', ⟨hy'U, hy'C⟩, hy'c⟩ := hcVW.2
    have hcU : c ∈ U := hx'c ▸ hx'U
    have hfcover : p ⁻¹' {c} ⊆ A ∪ C := fun z hz ↦ hcover (show p z ∈ U from hz ▸ hcU)
    obtain ⟨z, hzc, hzA, hzC⟩ := hcReg A C hA hC hfcover
      ⟨x', hx'c, hx'A⟩ ⟨y', hy'c, hy'C⟩
    have hzU : p z ∈ U := by
      change p z = c at hzc
      rw [hzc]
      exact hcU
    exact ⟨z, hzU, hzA, hzC⟩

/-- Compact fibers and closedness let us pass to the remaining points. -/
theorem isPreconnected_fiber_of_dense [T2Space X] (hpr : IsProperMap p)
    (ho : IsOpenMap p) (hd : Dense {b : B | IsPreconnected (p ⁻¹' {b})}) (b : B) :
    IsPreconnected (p ⁻¹' {b}) := by
  intro A C hA hC hcover hmeetA hmeetC
  by_contra hnone
  have hdisS : (p ⁻¹' {b}) ∩ (A ∩ C) = ∅ := Set.not_nonempty_iff_eq_empty.mp hnone
  have hnot (z : X) : z ∉ (p ⁻¹' {b}) ∩ (A ∩ C) := by
    rw [hdisS]
    simp
  let K : Set X := (p ⁻¹' {b}) ∩ A
  let L : Set X := (p ⁻¹' {b}) ∩ C
  have hcompact : IsCompact (p ⁻¹' {b}) := hpr.isCompact_preimage isCompact_singleton
  have hK : K = (p ⁻¹' {b}) ∩ Cᶜ := by
    ext z
    simp only [K, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hz, ha⟩
      exact ⟨hz, fun hc ↦ hnot z ⟨hz, ha, hc⟩⟩
    · rintro ⟨hz, hn⟩
      exact ⟨hz, (hcover hz).resolve_right hn⟩
  have hL : L = (p ⁻¹' {b}) ∩ Aᶜ := by
    ext z
    simp only [L, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨hz, fun ha ↦ hnot z ⟨hz, ha, hc⟩⟩
    · rintro ⟨hz, hn⟩
      exact ⟨hz, (hcover hz).resolve_left hn⟩
  have hKc : IsCompact K := hcompact.of_isClosed_subset (by rw [hK]; exact hcompact.isClosed.inter hC.isClosed_compl) inter_subset_left
  have hLc : IsCompact L := hcompact.of_isClosed_subset (by rw [hL]; exact hcompact.isClosed.inter hA.isClosed_compl) inter_subset_left
  have hKL : Disjoint K L := by
    apply Set.disjoint_left.mpr
    intro z hzK hzL
    exact hnot z ⟨hzK.1, hzK.2, hzL.2⟩
  obtain ⟨V, W, hV, hW, hKV, hLW, hVW⟩ :=
    (show SeparatedNhds K L from .of_isCompact_isCompact_isClosed hKc hLc hLc.isClosed hKL)
  let N : Set B := (p '' (V ∪ W)ᶜ)ᶜ
  have hN : IsOpen N := (hpr.isClosedMap _ (hV.union hW).isClosed_compl).isOpen_compl
  have hbN : b ∈ N := by
    rintro ⟨z, hz, hzb⟩
    have hzS : z ∈ p ⁻¹' {b} := hzb
    rcases hcover hzS with hzA | hzC
    · exact hz (Or.inl (hKV ⟨hzS, hzA⟩))
    · exact hz (Or.inr (hLW ⟨hzS, hzC⟩))
  obtain ⟨x, hxS, hxA⟩ := hmeetA
  obtain ⟨y, hyS, hyC⟩ := hmeetC
  have hxV := hKV ⟨hxS, hxA⟩
  have hyW := hLW ⟨hyS, hyC⟩
  have hbOpen : b ∈ N ∩ (p '' V ∩ p '' W) := ⟨hbN, ⟨x, hxV, hxS⟩, ⟨y, hyW, hyS⟩⟩
  obtain ⟨c, hcN, hcReg⟩ := hd.inter_open_nonempty _
    (hN.inter ((ho V hV).inter (ho W hW))) ⟨b, hbOpen⟩
  obtain ⟨x', hx'V, hx'c⟩ := hcN.2.1
  obtain ⟨y', hy'W, hy'c⟩ := hcN.2.2
  have hfcover : p ⁻¹' {c} ⊆ V ∪ W := by
    intro z hz
    by_contra h
    exact hcN.1 ⟨z, h, hz⟩
  obtain ⟨z, hzS, hzV, hzW⟩ := hcReg V W hV hW hfcover
    ⟨x', hx'c, hx'V⟩ ⟨y', hy'c, hy'W⟩
  exact Set.disjoint_left.mp hVW hzV hzW

end ComplexGeometry
