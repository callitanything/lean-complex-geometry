module

public import ComplexGeometry.Topology.Period.Cocycle.Covering
public import ComplexGeometry.Topology.Connectedness.ConnectedTrace

/-!
# Extending the transition constants of local primitives across a dense subset
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T] {U : Set X}
  {p : T → U} {u : T → R}

/-- On the part of each domain lying in the subset, the potential
agrees up to local constants with a function downstairs. -/
structure PeriodPrimitives (p : T → U) (u : T → R) where
  domain : X → Set X
  isOpen : ∀ i, IsOpen (domain i)
  mem : ∀ i, i ∈ domain i
  f : X → U → R
  primitive : ∀ i t, (p t).val ∈ domain i → ∃ r : R, ∀ᶠ s in 𝓝 t, u s = r + f i (p s)

namespace PeriodPrimitives

variable (D : PeriodPrimitives p u) (h : HasConnectedTrace U) {G : Type*}
  [Group G] [MulAction G T] (hp : IsQuotientCoveringMap p G)

include hp in
theorem local_difference {i j : X} {z : U} (hi : z.val ∈ D.domain i)
    (hj : z.val ∈ D.domain j) :
    ∀ᶠ y in 𝓝 z, D.f i y - D.f j y = D.f i z - D.f j z := by
  obtain ⟨t, rfl⟩ := hp.surjective z
  obtain ⟨r, hr⟩ := D.primitive i t hi
  obtain ⟨s, hs⟩ := D.primitive j t hj
  rw [← hp.isCoveringMap.isLocalHomeomorph.map_nhds_eq t, eventually_map]
  filter_upwards [hr, hs] with y hy hy'
  have h₁ := hy.symm.trans hy'
  have h₂ := hr.self_of_nhds.symm.trans hs.self_of_nhds
  rw [← add_left_cancel_iff (a := r),← add_sub_assoc,h₁,
    ← add_sub_assoc,h₂,add_sub_cancel_right,add_sub_cancel_right]

include hp h in
theorem constant_germ {i j x : X} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∃! a : R, ∀ᶠ z in comap (Subtype.val : U → X) (𝓝 x), D.f i z - D.f j z = a := by
  apply h.germ (fun z ↦ D.f i z - D.f j z)
  apply eventually_comap.mpr
  filter_upwards [(D.isOpen i).mem_nhds hi, (D.isOpen j).mem_nhds hj] with y hy hy' z hz
  exact D.local_difference hp (hz.symm ▸ hy) (hz.symm ▸ hy')

open Classical in
def delta (h : HasConnectedTrace U) (hp : IsQuotientCoveringMap p G) (i j x : X) : R :=
  if a : x ∈ D.domain i ∩ D.domain j then (D.constant_germ h hp a.1 a.2).choose else 0

theorem delta_germ {i j x : X} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∀ᶠ z in comap (Subtype.val : U → X) (𝓝 x), D.f i z - D.f j z = D.delta h hp i j x := by
  rw [delta, dite_eq_left (show x ∈ D.domain i ∩ D.domain j from ⟨hi, hj⟩)]
  exact (D.constant_germ h hp hi hj).choose_spec.1

theorem delta_eq {i j : X} {x : U} (hi : x.val ∈ D.domain i) (hj : x.val ∈ D.domain j) :
    D.delta h hp i j x.val = D.f i x - D.f j x := by
  exact ((eventually_comap.mp (D.delta_germ h hp hi hj)).self_of_nhds x rfl).symm

theorem delta_local {i j x : X} (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ∀ᶠ y in 𝓝 x, D.delta h hp i j y = D.delta h hp i j x := by
  have he := eventually_comap.mp (D.delta_germ h hp hi hj)
  filter_upwards [(D.isOpen i).mem_nhds hi, (D.isOpen j).mem_nhds hj,
    eventually_eventually_nhds.mpr he] with y hy hy' hy''
  exact (D.constant_germ h hp hy hy').unique (D.delta_germ h hp hy hy')
    (eventually_comap.mpr hy'')

def cocycle (h : HasConnectedTrace U) (hp : IsQuotientCoveringMap p G) : PeriodCocycle X R where
  domain := D.domain
  isOpen := D.isOpen
  mem := D.mem
  delta := D.delta h hp
  locally_constant _ _ _ hi hj := D.delta_local h hp hi hj
  add i j k x hi hj hk := by
    have := h.neBot x
    obtain ⟨z, ha, hb, hc⟩ := ((D.delta_germ h hp hi hj).and
      ((D.delta_germ h hp hj hk).and (D.delta_germ h hp hi hk))).exists
    rw [← ha, ← hb, ← hc]
    abel

open Classical in
def initial (x : X) : R := if hx : x ∈ U then D.f x ⟨x, hx⟩ else 0

theorem initial_val (x : U) : D.initial x.val = D.f x.val x := by
  rw [initial, dite_eq_left x.property]

theorem potential_val {i : X} (z : (D.cocycle h hp).Total) (x : U)
    (he : (D.cocycle h hp).proj z = x.val) (hi : x.val ∈ D.domain i) :
    (D.cocycle h hp).potential D.initial z =
      ((D.cocycle h hp).flat.coord i z).value + D.f i x := by
  have hz : (D.cocycle h hp).proj z ∈ (D.cocycle h hp).domain i := by rw [he]; exact hi
  rw [(D.cocycle h hp).potential_eq D.initial z hz, he, D.initial_val]
  change _ + D.delta h hp i x.val x.val + _ = _
  rw [D.delta_eq h hp hi (D.mem _), add_assoc, sub_add_cancel]

theorem compatible (t : (D.cocycle h hp).Total) (z : T)
    (he : (D.cocycle h hp).proj t = (p z).val) :
    ∃ r : R, ∀ᶠ ab : (D.cocycle h hp).Total × T in 𝓝 (t, z),
      (D.cocycle h hp).proj ab.1 = (p ab.2).val →
        (D.cocycle h hp).potential D.initial ab.1 = r + u ab.2 := by
  let i := (p z).val
  have hi : (D.cocycle h hp).proj t ∈ (D.cocycle h hp).core.baseSet i := by
    rw [he]
    exact D.mem _
  obtain ⟨r, hr⟩ := D.primitive i z (D.mem _)
  have hm : ∀ᶠ y in 𝓝 z, (p y).val ∈ D.domain i :=
    (continuous_subtypeVal.comp hp.continuous).continuousAt.preimage_mem_nhds
      ((D.isOpen i).mem_nhds (D.mem i))
  refine ⟨((D.cocycle h hp).flat.coord i t).value - r, ?_⟩
  filter_upwards [continuousAt_fst.eventually
    ((D.cocycle h hp).flat.coord_eventually t (i := i) hi),
    continuousAt_snd.eventually (hr.and hm)] with ab ha hb
  intro hab
  rw [D.potential_val h hp _ _ hab hb.2, ha, hb.1]
  abel

end PeriodPrimitives

end ComplexGeometry
