module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Covering.Quotient

/-!
# Discrete principal bundles from equivariant coordinate changes
-/

@[expose] public noncomputable section

open Set Function Filter
open scoped Topology

namespace ComplexGeometry

/-- Left translations commute with the changes of fiber coordinates. -/
structure FlatPrincipal {ι X G : Type*} [TopologicalSpace X] [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (D : FiberBundleCore ι X G) : Prop where
  equivariant : ∀ i j x, x ∈ D.baseSet i → x ∈ D.baseSet j →
    ∀ g h : G, D.coordChange i j x (g * h) = g * D.coordChange i j x h

namespace FlatPrincipal

variable {ι X G : Type*} [TopologicalSpace X] [Group G]
  [TopologicalSpace G] [DiscreteTopology G] {D : FiberBundleCore ι X G} (h : FlatPrincipal D)

def Total (_h : FlatPrincipal D) := D.TotalSpace

instance : TopologicalSpace h.Total := inferInstanceAs (TopologicalSpace D.TotalSpace)

def proj : h.Total → X := D.proj

def coord (i : ι) (z : h.Total) : G := (D.localTriv i z).2

def point (x : X) (g : G) : h.Total := (⟨x, g⟩ : D.TotalSpace)

instance : MulAction G h.Total where
  smul g z := h.point (h.proj z) (g * (show G from (show D.TotalSpace from z).2))
  one_smul := by
    intro z
    change D.TotalSpace at z
    cases z with
    | mk x v =>
      change G at v
      change (⟨x, (1 : G) * v⟩ : D.TotalSpace) = ⟨x, v⟩
      simp
  mul_smul := by
    intro a b z
    change D.TotalSpace at z
    cases z with
    | mk x v =>
      change G at v
      change (⟨x, (a * b) * v⟩ : D.TotalSpace) = ⟨x, a * (b * v)⟩
      rw [mul_assoc]

theorem coord_change (z : h.Total) {i j : ι} (hi : h.proj z ∈ D.baseSet i)
    (hj : h.proj z ∈ D.baseSet j) :
    h.coord j z = D.coordChange i j (h.proj z) (h.coord i z) := by
  change D.coordChange (D.indexAt (h.proj z)) j (h.proj z) (show G from (show D.TotalSpace from z).2) =
    D.coordChange i j (h.proj z) (D.coordChange (D.indexAt (h.proj z)) i (h.proj z)
      (show G from (show D.TotalSpace from z).2))
  symm
  exact D.coordChange_comp _ _ _ _ ⟨⟨D.mem_baseSet_at _, hi⟩, hj⟩ _

theorem coord_eventually (z : h.Total) {i : ι} (hi : h.proj z ∈ D.baseSet i) :
    ∀ᶠ y in 𝓝 z, h.coord i y = h.coord i z := by
  have hz : (show D.TotalSpace from z) ∈ (D.localTriv i).source := hi
  have hc : ContinuousAt (h.coord i) z :=
    continuous_snd.continuousAt.comp ((D.localTriv i).toOpenPartialHomeomorph.continuousAt hz)
  have hh := hc.preimage_mem_nhds ((isOpen_discrete {h.coord i z}).mem_nhds (mem_singleton _))
  filter_upwards [hh] with y hy
  exact hy

theorem coord_smul (z : h.Total) (g : G) {i : ι} (hi : h.proj z ∈ D.baseSet i) :
    h.coord i (g • z) = g * h.coord i z := by
  change D.coordChange (D.indexAt (h.proj z)) i (h.proj z)
      (g * (show G from (show D.TotalSpace from z).2)) =
    g * D.coordChange (D.indexAt (h.proj z)) i (h.proj z)
      (show G from (show D.TotalSpace from z).2)
  exact h.equivariant _ _ _ (D.mem_baseSet_at _) hi g _

theorem quotient : IsQuotientCoveringMap h.proj G := by
  apply (isQuotientCoveringMap_iff_isCoveringMap_and h.proj G).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (IsEvenlyCovered.of_trivialization (t := D.localTriv (D.indexAt x))
      (D.mem_localTrivAt_baseSet x)).to_isEvenlyCovered_preimage
  · intro x
    exact ⟨h.point x 1, rfl⟩
  · constructor
    intro g
    apply continuous_iff_continuousAt.mpr
    intro z
    let i := D.indexAt (h.proj z)
    let e := (D.localTriv i).toOpenPartialHomeomorph
    have hi : h.proj z ∈ D.baseSet i := D.mem_baseSet_at _
    have ht : (h.proj z, g * h.coord i z) ∈ e.target := by
      exact (D.mem_localTriv_target i _).2 hi
    have hp : ContinuousAt h.proj z := D.continuous_proj.continuousAt
    have hpair : ContinuousAt (fun y : h.Total => (h.proj y, g * h.coord i z)) z :=
      hp.prodMk continuousAt_const
    have hh : ContinuousAt (fun y : h.Total => e.symm (h.proj y, g * h.coord i z)) z :=
      ContinuousAt.comp' (f := fun y : h.Total => (h.proj y, g * h.coord i z))
        (e.symm.continuousAt ht) hpair
    apply hh.congr_of_eventuallyEq
    have hmem : ∀ᶠ y in 𝓝 z, h.proj y ∈ D.baseSet i :=
      hp.preimage_mem_nhds ((D.isOpen_baseSet i).mem_nhds hi)
    filter_upwards [hmem, h.coord_eventually z hi] with y hy hyc
    have hsrc : (g • y : h.Total) ∈ e.source := hy
    have hleft := e.left_inv hsrc
    symm
    have hchart : e (g • y) = (h.proj y, g * h.coord i z) := by
      apply Prod.ext
      · rfl
      · change h.coord i (g • y) = g * h.coord i z
        rw [h.coord_smul y g hy, hyc]
    rw [← hchart]
    exact hleft
  · constructor
    · intro a b z hab
      have hh := congrArg (h.coord (D.indexAt (h.proj z))) hab
      rw [h.coord_smul z a (D.mem_baseSet_at _), h.coord_smul z b (D.mem_baseSet_at _)] at hh
      exact mul_right_cancel hh
  · intro z w
    constructor
    · intro hzw
      have hh : (show D.TotalSpace from z).proj = (show D.TotalSpace from w).proj := hzw
      change D.TotalSpace at z w
      cases z with
      | mk x a =>
        cases w with
        | mk y b =>
          change x = y at hh
          subst y
          change G at a b
          refine ⟨a * b⁻¹, ?_⟩
          change (⟨x, (a * b⁻¹) * b⟩ : D.TotalSpace) = ⟨x, a⟩
          simp
    · rintro ⟨g, rfl⟩
      rfl

end FlatPrincipal

end ComplexGeometry
