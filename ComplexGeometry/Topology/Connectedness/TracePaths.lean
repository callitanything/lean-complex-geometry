module

public import ComplexGeometry.Topology.Connectedness.ConnectedTrace
import ComplexGeometry.Topology.Covering.Components.ProjectedPath
import ComplexGeometry.Topology.Period.Path.PathInduction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Moving paths off the complement of an open set

At each intermediate endpoint choose two short paths to the dense open
and join their new endpoints inside its trace. A simply connected
neighborhood absorbs this change up to homotopy.
-/

public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry.HasConnectedTrace

variable {X : Type*} [TopologicalSpace X] {U : Set X}

private theorem trace_path {W : Set X}
    (hc : IsPathConnected ((Subtype.val : U → X) ⁻¹' W))
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hxw : x ∈ W) (hyw : y ∈ W) :
    ∃ δ : Path x y, range δ ⊆ U ∩ W := by
  obtain ⟨δ, hδ⟩ := hc.joinedIn ⟨x, hx⟩ hxw ⟨y, hy⟩ hyw
  refine ⟨δ.map continuous_subtypeVal, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨(δ t).property, hδ t⟩

variable [LocallyPathConnectedSpace X] (h : HasConnectedTrace U)
  (hs : ∀ x : X, ∃ S : Set X, x ∈ S ∧ IsOpen S ∧ IsSimplyConnected S)

include h in
private theorem short_path (x : X) {A : Set X} (ha : A ∈ 𝓝 x) :
    ∃ y ∈ U, ∃ γ : Path x y, range γ ⊆ A := by
  obtain ⟨V, ⟨ho, hm, hc⟩, hv⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp ha
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff_nhds.mp (h.dense x) _ (ho.mem_nhds hm)
  obtain ⟨γ, hγ⟩ := hc.joinedIn x hm y hy
  exact ⟨y, hy', γ, by rintro _ ⟨t, rfl⟩; exact hv (hγ t)⟩

include h hs

/-- The endpoints can be moved into the subset along paths in
arbitrarily small neighborhoods. -/
theorem exists_path_with_ends {a b : X} (γ : Path a b) (A B : Set X)
    (ha : A ∈ 𝓝 a) (hb : B ∈ 𝓝 b) :
    ∃ x ∈ U, ∃ y ∈ U, ∃ (α : Path a x) (δ : Path x y) (β : Path y b),
      range α ⊆ A ∧ range δ ⊆ U ∧ range β ⊆ B ∧
      (α.trans (δ.trans β)).Homotopic γ := by
  let R (a b : X) (p : Path a b) : Prop :=
    ∀ A B : Set X, A ∈ 𝓝 a → B ∈ 𝓝 b →
      ∃ x ∈ U, ∃ y ∈ U, ∃ (α : Path a x) (δ : Path x y) (β : Path y b),
        range α ⊆ A ∧ range δ ⊆ U ∧ range β ⊆ B ∧
        (α.trans (δ.trans β)).Homotopic p
  have hlocal (z : X) : ∃ W ∈ 𝓝 z, ∀ (a b : X) (p : Path a b), range p ⊆ W → R a b p := by
    obtain ⟨S, hz, ho, hc⟩ := hs z
    obtain ⟨W, hw, hzw, hws, hp⟩ := h z S (ho.mem_nhds hz)
    refine ⟨W, hw.mem_nhds hzw, ?_⟩
    intro a b p hpr A B ha hb
    obtain ⟨x, hx, α, hα⟩ := h.short_path a
      (inter_mem ha (hw.mem_nhds (hpr ⟨0, p.source⟩)))
    obtain ⟨y, hy, β, hβ⟩ := h.short_path b
      (inter_mem hb (hw.mem_nhds (hpr ⟨1, p.target⟩)))
    obtain ⟨δ, hδ⟩ := trace_path hp hx hy (hα ⟨1, α.target⟩).2 (hβ ⟨1, β.target⟩).2
    refine ⟨x, hx, y, hy, α, δ, β.symm, hα.trans inter_subset_left,
      hδ.trans inter_subset_left, by rw [Path.symm_range]; exact hβ.trans inter_subset_left, ?_⟩
    apply homotopic_of_range_subset hc _ (hpr.trans hws)
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact (union_subset (hα.trans inter_subset_right) (union_subset
      (hδ.trans inter_subset_right) (hβ.trans inter_subset_right))).trans hws
  have htrans {a b c : X} (p : Path a b) (q : Path b c) (hp : R a b p) (hq : R b c q) :
      R a c (p.trans q) := by
    intro A B ha hb
    obtain ⟨S, hm, ho, hc⟩ := hs b
    obtain ⟨W, hw, hbw, hws, hpath⟩ := h b S (ho.mem_nhds hm)
    obtain ⟨x, hx, y, hy, α, δ, β, hα, hδ, hβ, he⟩ := hp A W ha (hw.mem_nhds hbw)
    obtain ⟨y', hy', z, hz, α', δ', β', hα', hδ', hβ', he'⟩ := hq W B (hw.mem_nhds hbw) hb
    obtain ⟨ε, hε⟩ := trace_path hpath hy hy' (hβ ⟨0, β.source⟩) (hα' ⟨1, α'.target⟩)
    have hmid : ε.Homotopic (β.trans α') := by
      apply homotopic_of_range_subset hc ((hε.trans inter_subset_right).trans hws)
      rw [Path.trans_range]
      exact (union_subset hβ hα').trans hws
    refine ⟨x, hx, z, hz, α, δ.trans (ε.trans δ'), β', hα, ?_, hβ', ?_⟩
    · rw [Path.trans_range, Path.trans_range]
      exact union_subset hδ (union_subset (hε.trans inter_subset_left) hδ')
    · apply Path.Homotopic.Quotient.eq.mp
      rw [Path.Homotopic.Quotient.mk_trans p q, ← Path.Homotopic.Quotient.eq.mpr he,
        ← Path.Homotopic.Quotient.eq.mpr he']
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr hmid,
        Path.Homotopic.Quotient.trans_assoc]
  have hhom {a b : X} {p q : Path a b} (he : p.Homotopic q) (hp : R a b p) : R a b q := by
    intro A B ha hb
    obtain ⟨x, hx, y, hy, α, δ, β, hα, hδ, hβ, hh⟩ := hp A B ha hb
    exact ⟨x, hx, y, hy, α, δ, β, hα, hδ, hβ, hh.trans he⟩
  exact path_induction_of_local R hlocal htrans hhom γ A B ha hb

/-- Endpoints already in an open subset can be kept fixed. -/
theorem exists_path (ho : IsOpen U) {x y : U} (γ : Path x.val y.val) :
    ∃ δ : Path x y, (δ.map continuous_subtypeVal).Homotopic γ := by
  obtain ⟨_, _, _, _, α, δ, β, hα, hδ, hβ, he⟩ :=
    h.exists_path_with_ends hs γ U U (ho.mem_nhds x.property) (ho.mem_nhds y.property)
  let p := α.trans (δ.trans β)
  have hp : range p ⊆ U := by
    rw [Path.trans_range, Path.trans_range]
    exact union_subset hα (union_subset hδ hβ)
  exact ⟨{ toFun := fun t ↦ ⟨p t, hp ⟨t, rfl⟩⟩
           continuous_toFun := p.continuous.subtype_mk _
           source' := Subtype.ext p.source
           target' := Subtype.ext p.target }, he⟩

theorem surjective_fundamentalGroup_map (ho : IsOpen U) (x : U) :
    Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X)) x) := by
  intro g
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  obtain ⟨δ, hδ⟩ := h.exists_path hs ho (x := x) (y := x) γ
  exact ⟨.of (.mk δ), congrArg FundamentalGroup.fromPath
    ((Path.Homotopic.Quotient.eq.mpr hδ).trans hγ)⟩

end ComplexGeometry.HasConnectedTrace
