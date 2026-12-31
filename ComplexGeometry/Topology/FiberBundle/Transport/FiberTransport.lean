module

public import ComplexGeometry.Topology.Covering.Lift.HomotopyInduction

/-!
# Transport of continuous families of fiber coordinates

The predicate R at a base point specifies the permitted maps from the
typical fiber. Local transport is required to preserve R. For example,
one can require biholomorphic maps on the fibers even though the base
parameter varies only continuously.
-/

@[expose] public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {D F Y B ι : Type*} [TopologicalSpace D] [TopologicalSpace F]
  [TopologicalSpace Y] [TopologicalSpace B]

/-- Data for transport of a class of parametrizations in a single open set. -/
structure FiberTransport (R : B → (F → Y) → Prop) (U : Set B) where
  move : B → Y → Y
  stay : ∀ b ∈ U, ∀ e, R b e → ∀ w, move b (e w) = e w
  continuousAt : ∀ b ∈ U, ∀ c ∈ U, ∀ e, R b e → ∀ w,
    ContinuousAt (uncurry move) (c, e w)
  preserve : ∀ b ∈ U, ∀ c ∈ U, ∀ e, R b e → R c (move c ∘ e)

variable {U : Set B} {R : B → (F → Y) → Prop} {f g : D → B}

theorem FiberTransport.step (T : FiberTransport R U) (ho : IsOpen U)
    (hf : Continuous f) (hg : Continuous g) (hl : LocalStep U f g)
    {e : D → F → Y} (he : Continuous (uncurry e)) (hr : ∀ x, R (f x) (e x)) :
    ∃ e' : D → F → Y, Continuous (uncurry e') ∧ (∀ x, R (g x) (e' x)) ∧
      ∀ x, f x = g x → e' x = e x := by
  classical
  let e' := fun x ↦ if f x ∈ U ∧ g x ∈ U then T.move (g x) ∘ e x else e x
  have heq (x : D) (h : f x = g x) : e' x = e x := by
    dsimp only [e']
    split
    · rename_i hx
      rw [← h]
      exact funext (T.stay _ hx.1 _ (hr x))
    · rfl
  refine ⟨e', continuous_iff_continuousAt.mpr ?_, ?_, heq⟩
  · rintro ⟨x, w⟩
    rcases hl x with h | h
    · have hm := T.continuousAt _ h.1 _ h.2 _ (hr x) w
      let a : D × F → B × Y := fun z ↦ (g z.1, uncurry e z)
      have ha : Continuous a := (hg.comp continuous_fst).prodMk he
      have ht : ContinuousAt (uncurry T.move ∘ a) (x, w) := hm.comp_of_eq ha.continuousAt rfl
      apply ht.congr_of_eventuallyEq
      have hf' := (ho.preimage (hf.comp (continuous_fst (Y := F)))).mem_nhds
        (show (x, w) ∈ (f ∘ Prod.fst) ⁻¹' U from h.1)
      have hg' := (ho.preimage (hg.comp (continuous_fst (Y := F)))).mem_nhds
        (show (x, w) ∈ (g ∘ Prod.fst) ⁻¹' U from h.2)
      filter_upwards [hf', hg'] with y hy hy'
      change f y.1 ∈ U at hy
      change g y.1 ∈ U at hy'
      simp only [uncurry, e', ite_eq_left (And.intro hy hy'), comp_apply, a]
    · apply he.continuousAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt (x := (x, w)) h] with y hy
      exact congrFun (heq y.1 hy) y.2
  · intro x
    rcases hl x with h | h
    · dsimp only [e']
      rw [ite_eq_left h]
      exact T.preserve _ h.1 _ h.2 _ (hr x)
    · rw [heq x h.eq_of_nhds, ← h.eq_of_nhds]
      exact hr x

theorem exists_transport_along_homotopy [NormalSpace D] [ParacompactSpace D] [T2Space D]
    {K A : Set D} (hK : IsCompact K) {U : ι → Set B}
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ b, ∃ i, b ∈ U i) (T : ∀ i, FiberTransport R (U i))
    {H : ℝ → D → B} (hH : Continuous (uncurry H)) (hrel : ∀ x ∉ K, ∀ t, H t x = H 0 x)
    (hA : ∀ x ∈ A, ∀ t, H t x = H 0 x)
    {e : D → F → Y} (he : Continuous (uncurry e)) (hr : ∀ x, R (H 0 x) (e x)) :
    ∃ e' : D → F → Y, Continuous (uncurry e') ∧ (∀ x, R (H 1 x) (e' x)) ∧ EqOn e' e A := by
  let P := fun (f : D → B) ↦ ∃ a : D → F → Y, Continuous (uncurry a) ∧
    (∀ x, R (f x) (a x)) ∧ EqOn a e A
  apply homotopy_induction_of_compact_support (P := P) hK U ho hc hH hrel hA _
    ⟨e, he, hr, fun _ _ ↦ rfl⟩ 1
  rintro i f g hf hg hfg hfg' ⟨a, ha, har, hae⟩
  obtain ⟨b, hb, hbr, hba⟩ := (T i).step (ho i) hf hg hfg' ha har
  exact ⟨b, hb, hbr, fun x hx ↦ (hba x (hfg hx)).trans (hae hx)⟩

end ComplexGeometry
