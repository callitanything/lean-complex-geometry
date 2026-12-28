module

public import ComplexGeometry.Topology.Map.Finite.OpenFiniteFibres
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuous selection from finite fibres

Persistence gives an open projection even at a multiple root. Constancy
of the number of distinct points then makes the projection a covering.
An open test holding on a constant number of points cannot change along
a continuous selection on a connected parameter space.
-/

@[expose] public noncomputable section

open Set Function Filter
open scoped Topology

namespace ComplexGeometry.FiniteSelection

variable {A Z : Type*} (S : A → Finset Z)

/-- Total space of a finite family, with the subspace topology. -/
abbrev Graph := {p : A × Z // p.2 ∈ S p.1}

def proj (p : Graph S) : A := p.val.1

def fibreEquiv (a : A) : {p : Graph S // proj S p = a} ≃ ↥(S a) where
  toFun p := ⟨p.val.val.2, Eq.ndrec (motive := fun b ↦ p.val.val.2 ∈ S b)
    p.val.property p.property⟩
  invFun z := ⟨⟨(a, z.val), z.property⟩, rfl⟩
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext p.property.symm rfl))
  right_inv _ := rfl

private def testEquiv (U : Set (A × Z)) [∀ p, Decidable (p ∈ U)] (a : A) :
    {p : {q : Graph S // q.val ∈ U} // proj S p.val = a} ≃
      ↥((S a).filter (fun z ↦ (a, z) ∈ U)) where
  toFun p := ⟨p.val.val.val.2, by
    apply Finset.mem_filter.mpr
    exact Eq.ndrec (motive := fun b ↦ p.val.val.val.2 ∈ S b ∧ (b, p.val.val.val.2) ∈ U)
      ⟨p.val.val.property, p.val.property⟩ p.property⟩
  invFun z := ⟨⟨⟨(a, z.val), (Finset.mem_filter.mp z.property).1⟩,
    (Finset.mem_filter.mp z.property).2⟩, rfl⟩
  left_inv p := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext p.property.symm rfl)))
  right_inv _ := rfl

variable [TopologicalSpace A] [TopologicalSpace Z] {S : A → Finset Z}

theorem continuous_proj : Continuous (proj S) := continuous_fst.comp continuous_subtypeVal

theorem isOpenMap_proj
    (hp : ∀ a, ∀ z ∈ S a, ∀ V ∈ 𝓝 z, ∀ᶠ b in 𝓝 a, ∃ w ∈ S b, w ∈ V) :
    IsOpenMap (proj S) := by
  intro U hu
  obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨⟨a,z⟩,hz⟩, hwz, rfl⟩
  obtain ⟨V, hv, B, hb, h⟩ := mem_nhds_prod_iff.mp (hw.mem_nhds
    (show (a,z) ∈ W from hwz))
  change _ ∈ 𝓝 a
  filter_upwards [hv, hp a z hz B hb] with b hb' h'
  obtain ⟨w, hw', hw''⟩ := h'
  exact ⟨⟨(b,w), hw'⟩, h ⟨hb', hw''⟩, rfl⟩

variable [T2Space A] [T2Space Z]

theorem isCoveringMap_proj {a : A}
    (hp : ∀ a, ∀ z ∈ S a, ∀ V ∈ 𝓝 z, ∀ᶠ b in 𝓝 a, ∃ w ∈ S b, w ∈ V)
    (hne : (S a).Nonempty) (hc : ∀ b, (S b).card = (S a).card) :
    IsCoveringMap (proj S) := by
  apply isCoveringMap_of_open_of_constant_card continuous_proj (isOpenMap_proj hp)
    (Finset.card_pos.mpr hne)
  intro b
  rw [Nat.card_congr (fibreEquiv S b), Nat.card_eq_fintype_card, Fintype.card_coe, hc b]

theorem isClopen_test {U : Set (A × Z)} [∀ p, Decidable (p ∈ U)] {d : ℕ}
    (ho : IsOpenMap (proj S)) (hu : ∀ a, ∀ z ∈ S a, (a,z) ∈ U → U ∈ 𝓝 (a,z))
    (hc : ∀ a, ((S a).filter (fun z ↦ (a,z) ∈ U)).card = d) :
    IsClopen {p : Graph S | p.val ∈ U} := by
  have h : IsOpen {p : Graph S | p.val ∈ U} := isOpen_iff_mem_nhds.mpr fun p hp ↦
    continuous_subtypeVal.continuousAt.preimage_mem_nhds (hu _ _ p.property hp)
  refine isClopen_of_open_of_constant_card (d := d) continuous_proj ho h
    (fun a ↦ Finite.of_injective _ (testEquiv S U a).injective) (fun a ↦ ?_)
  refine (Nat.card_congr (testEquiv S U a)).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hc a]

theorem exists_continuous [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hp : ∀ a, ∀ z ∈ S a, ∀ V ∈ 𝓝 z, ∀ᶠ b in 𝓝 a, ∃ w ∈ S b, w ∈ V)
    {a : A} {z : Z} (hz : z ∈ S a) (hc : ∀ b, (S b).card = (S a).card) :
    ∃ g : C(A, Z), g a = z ∧ ∀ b, g b ∈ S b := by
  have hcov := isCoveringMap_proj hp ⟨z, hz⟩ hc
  obtain ⟨G, ⟨he, hh⟩, _⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id A)
    a ⟨(a,z), hz⟩ rfl
  refine ⟨⟨fun b ↦ (G b).val.2, continuous_snd.comp
    (continuous_subtypeVal.comp G.continuous)⟩, congrArg (fun q ↦ q.val.2) he, fun b ↦ ?_⟩
  have h : proj S (G b) = b := congrFun hh b
  exact Eq.ndrec (motive := fun c ↦ (G b).val.2 ∈ S c) (G b).property h

theorem test_iff [PreconnectedSpace A] {g : C(A, Z)}
    (hp : ∀ a, ∀ z ∈ S a, ∀ V ∈ 𝓝 z, ∀ᶠ b in 𝓝 a, ∃ w ∈ S b, w ∈ V)
    (hg : ∀ b, g b ∈ S b) {U : Set (A × Z)} [∀ p, Decidable (p ∈ U)] {d : ℕ}
    (hu : ∀ a, ∀ z ∈ S a, (a,z) ∈ U → U ∈ 𝓝 (a,z))
    (hc : ∀ a, ((S a).filter (fun z ↦ (a,z) ∈ U)).card = d) (a b : A) :
    (a,g a) ∈ U ↔ (b,g b) ∈ U := by
  let G : A → Graph S := fun x ↦ ⟨(x,g x), hg x⟩
  have hG : Continuous G := (continuous_id.prodMk g.continuous).subtype_mk _
  have h := isClopen_iff.mp ((isClopen_test (isOpenMap_proj hp) hu hc).preimage hG)
  change a ∈ G ⁻¹' {p : Graph S | p.val ∈ U} ↔ b ∈ G ⁻¹' {p : Graph S | p.val ∈ U}
  rcases h with he | he <;> simp [he]

end ComplexGeometry.FiniteSelection
