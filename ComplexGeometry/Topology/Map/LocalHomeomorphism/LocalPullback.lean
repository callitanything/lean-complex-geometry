module

public import Mathlib.Topology.IsLocalHomeomorph

/-!
# A local pullback of a local homeomorphism

The two coordinates need only present the pullback over one open set. The
second coordinate, in particular, need not be continuous outside that set.
-/

public section

open Function Set
open scoped Topology

namespace ComplexGeometry

variable {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace T]

/-- A criterion for a local inverse at one point of a pullback in local coordinates. -/
theorem exists_localHomeomorph_of_pullback {p : X → Y} {a : X → Z} {q : Z → T} {g : Y → T}
    {U : Set Y} {x : X} (hU : IsOpen U) (hx : p x ∈ U)
    (hp : Continuous p) (ha : ∀ r, p r ∈ U → ContinuousAt a r)
    (hi : ∀ (b : Y → X) y, p (b y) ∈ U → ContinuousAt (p ∘ b) y →
      ContinuousAt (a ∘ b) y → ContinuousAt b y)
    (hg : ContinuousOn g U) (he : ∀ r, p r ∈ U → q (a r) = g (p r))
    (hpb : ∀ y ∈ U, ∀ z, q z = g y → ∃! r, p r = y ∧ a r = z)
    (hq : ∃ e : OpenPartialHomeomorph Z T, a x ∈ e.source ∧ q = e) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ p = e := by
  classical
  obtain ⟨e, hex, heq⟩ := hq
  let V := U ∩ g ⁻¹' e.target
  let W := p ⁻¹' V ∩ a ⁻¹' e.source
  have hV : IsOpen V := hg.isOpen_inter_preimage hU e.open_target
  have hW : IsOpen W := by
    apply ContinuousOn.isOpen_inter_preimage _ (hV.preimage hp) e.open_source
    intro r hr
    exact (ha r hr.1).continuousWithinAt
  have hcompat (y : Y) (hy : y ∈ V) : q (e.symm (g y)) = g y := by
    rw [heq, e.right_inv hy.2]
  let b : Y → X := fun y ↦ if hy : y ∈ V then Classical.choose (hpb y hy.1 _ (hcompat y hy)).exists else x
  have hb (y : Y) (hy : y ∈ V) : p (b y) = y ∧ a (b y) = e.symm (g y) := by
    simp only [b, dite_eq_left hy]
    exact Classical.choose_spec (hpb y hy.1 _ (hcompat y hy)).exists
  have hmap : MapsTo b V W := by
    intro y hy
    change p (b y) ∈ V ∧ a (b y) ∈ e.source
    rw [(hb y hy).1, (hb y hy).2]
    exact ⟨hy, e.symm.map_source hy.2⟩
  have hleft : LeftInvOn b p W := by
    intro r hr
    apply (hpb (p r) hr.1.1 (e.symm (g (p r))) (hcompat (p r) hr.1)).unique
    · exact hb (p r) hr.1
    · refine ⟨rfl, ?_⟩
      rw [← he r hr.1.1, heq, e.left_inv hr.2]
  have hcont : ContinuousOn b V := by
    intro y hy
    have hn := hV.mem_nhds hy
    apply ContinuousAt.continuousWithinAt
    apply hi b y
    · rw [(hb y hy).1]
      exact hy.1
    · apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [hn] with z hz
      exact (hb z hz).1
    · apply ((e.symm.continuousAt hy.2).comp (hg.continuousAt (hU.mem_nhds hy.1))).congr_of_eventuallyEq
      filter_upwards [hn] with z hz
      exact (hb z hz).2
  let e' : OpenPartialHomeomorph X Y :=
    { toFun := p
      invFun := b
      source := W
      target := V
      map_source' := fun _ h ↦ h.1
      map_target' := hmap
      left_inv' := hleft
      right_inv' := fun y hy ↦ (hb y hy).1
      open_source := hW
      open_target := hV
      continuousOn_toFun := hp.continuousOn
      continuousOn_invFun := hcont }
  refine ⟨e', ?_, rfl⟩
  refine ⟨⟨hx, ?_⟩, hex⟩
  change g (p x) ∈ e.target
  rw [← he x hx, heq]
  exact e.map_source hex

/-- The projection of a fiber product in the subspace topology. -/
theorem isLocalHomeomorph_fst_of_pullback {q : Z → T} {g : Y → T}
    (hq : IsLocalHomeomorph q) (hg : Continuous g) :
    IsLocalHomeomorph (fun x : {r : Y × Z // g r.1 = q r.2} ↦ x.val.1) := by
  intro x
  apply exists_localHomeomorph_of_pullback (a := fun r : {r : Y × Z // g r.1 = q r.2} ↦ r.val.2)
    (q := q) (g := g) (U := univ) isOpen_univ (mem_univ _)
    (continuous_fst.comp continuous_subtypeVal)
  · intro r hr
    exact continuous_snd.continuousAt.comp continuous_subtypeVal.continuousAt
  · intro b y hb hpb hab
    have hc : ContinuousAt ((Subtype.val : {r : Y × Z // g r.1 = q r.2} → Y × Z) ∘ b) y := by
      exact hpb.prodMk hab
    change Filter.Tendsto b (𝓝 y) (𝓝 (b y))
    rw [tendsto_subtype_rng]
    exact hc
  · exact hg.continuousOn
  · intro r hr
    exact r.property.symm
  · intro y hy z hz
    refine ⟨⟨(y, z), hz.symm⟩, ⟨rfl, rfl⟩, ?_⟩
    intro r hr
    apply Subtype.ext
    exact Prod.ext hr.1 hr.2
  · exact hq x.val.2

end ComplexGeometry
