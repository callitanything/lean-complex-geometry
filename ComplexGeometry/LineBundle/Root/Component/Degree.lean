module

import ComplexGeometry.LineBundle.Section.Compact
import ComplexGeometry.LineBundle.Root.Component.Order
public import ComplexGeometry.LineBundle.Picard.Basic
public import ComplexGeometry.LineBundle.Root.Component.Basic
import ComplexGeometry.LineBundle.Picard.Order
import ComplexGeometry.LineBundle.Root.RootCover
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers

/-!
# Degrees and connectedness of a root covering

A frame of the least positive trivial power gives a connected space
over any connected Hausdorff complex manifold. Compactness is needed for
the converse when the frame is arbitrary.
-/

public section

open Function Set MulAction
open scoped Manifold ContDiff Pointwise

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [ConnectedSpace M] (a : L.Root s hn hs)

instance instCompactSpaceComponent [CompactSpace M] : CompactSpace (component a) := by
  exact isCompact_iff_compactSpace.mp ((isClosed_connectedComponent (x := a)).isCompact)

theorem isProperMap_componentBase : IsProperMap (componentBase a) := by
  apply isProperMap_of_constant_card (d := Nat.card (componentGroup a))
    (isLocalDiffeomorph_componentBase a).isLocalHomeomorph
  · exact Nat.card_pos
  · exact card_fiber_componentBase a

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem connectedSpace_iff_componentGroup :
    ConnectedSpace (L.Root s hn hs) ↔ componentGroup a = ⊤ := by
  constructor
  · intro h
    let : ConnectedSpace (L.Root s hn hs) := h
    apply top_unique
    intro g hg
    apply (mem_componentStabilizer_iff ⟨a, mem_connectedComponent⟩ g).mpr
    change g • a ∈ connectedComponent a
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  · intro h
    have hall : connectedComponent a = univ := by
      apply eq_univ_iff_forall.mpr
      intro y
      obtain ⟨x, hx⟩ := surjective_componentBase a y.base
      obtain ⟨g, hg, _⟩ := existsUnique_smul (hx.trans rfl)
      have hmem : g ∈ componentGroup a := by rw [h]; trivial
      have hz : g • x.val ∈ connectedComponent a := (mem_componentStabilizer_iff x g).mp hmem
      rw [hg] at hz
      exact hz
    apply connectedSpace_iff_univ.mpr
    rw [← hall]
    exact isConnected_connectedComponent

theorem connectedSpace_of_orderOf (h : n = orderOf L.picardClass) :
    ConnectedSpace (L.Root s hn hs) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  obtain ⟨a, _⟩ := surjective_base (s := s) (hn := hn) (hs := hs) y
  exact (connectedSpace_iff_componentGroup a).mpr (componentGroup_eq_top_of_orderOf a h)

variable [CompactSpace M]

theorem card_componentGroup_dvd_of_isTrivial (d : ℕ) (h : (L.power d).IsTrivial) :
    Nat.card (componentGroup a) ∣ d := by
  obtain ⟨t, ht⟩ := h
  let q := isLocalDiffeomorph_componentBase a
  let v : ((L.power d).pullback q.contMDiff).sections := (L.power d).pullbackSections q.contMDiff t
  have hv : ∀ x, v.val x ≠ 0 := fun x ↦ ht (componentBase a x)
  let u : ((L.power d).pullback q.contMDiff).sections :=
    ⟨fun x ↦ x.val.value ^ d, (L.pullback q.contMDiff).pow_mem_power (componentFrame a).property d⟩
  obtain ⟨c, hc⟩ := proportional_to_frame u v hv
  apply (existsUnique_descended_frame_iff a d).mp
  refine ⟨c • t, ?_, ?_⟩
  · intro x
    have he := congrFun (congrArg Subtype.val hc) x
    change c * t.val (componentBase a x) = x.val.value ^ d at he
    exact he
  · intro z hz
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := surjective_componentBase a y
    have he := congrFun (congrArg Subtype.val hc) x
    change c * t.val (componentBase a x) = x.val.value ^ d at he
    change z.val (componentBase a x) = c * t.val (componentBase a x)
    rw [hz x, he]

theorem card_componentGroup_eq_orderOf :
    Nat.card (componentGroup a) = orderOf L.picardClass := by
  apply Nat.dvd_antisymm
  · apply card_componentGroup_dvd_of_isTrivial a
    exact (L.isTrivial_natPower_iff _).mpr (dvd_refl _)
  · exact orderOf_dvd_card_componentGroup a

theorem connectedSpace_iff_orderOf :
    ConnectedSpace (L.Root s hn hs) ↔ n = orderOf L.picardClass := by
  obtain ⟨y⟩ := (inferInstance : Nonempty M)
  obtain ⟨a, _⟩ := surjective_base (s := s) (hn := hn) (hs := hs) y
  constructor
  · intro h
    have htop := (connectedSpace_iff_componentGroup a).mp h
    have hn' : Nat.card (componentGroup a) = n := by
      rw [htop]
      let : NeZero n := ⟨hn.ne'⟩
      simpa using Complex.card_rootsOfUnity n
    exact hn'.symm.trans (card_componentGroup_eq_orderOf a)
  · exact connectedSpace_of_orderOf

end ComplexGeometry.LineCocycle.Root
