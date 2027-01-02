module

import ComplexGeometry.Topology.Covering.Quotient.IntermediateQuotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Covering.Quotient

/-!
# Counting the sheets of a map with an equivariant bijective lift
-/

public section

open Function Set

namespace ComplexGeometry

variable {U V X Y G H : Type*} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]
  [MulAction G U] [MulAction H V] {p : U → X} {q : V → Y} {f : X → Y}

/-- Normality of the image subgroup is unnecessary. Infinite cardinalities
on either side are recorded by zero. -/
theorem card_fiber_of_equivariant_lift (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q H) (e : U ≃ V) (φ : G →* H)
    (he : ∀ (g : G) (x : U), e (g • x) = φ g • e x) (hf : q ∘ e = f ∘ p) (y : Y) :
    Nat.card {x // f x = y} = φ.range.index := by
  classical
  obtain ⟨l, hl, _, hd⟩ := exists_quotient_factor_of_subgroup hq φ.range
  let r := orbitProjection φ.range (X := V)
  have hr (a b : U) : r (e a) = r (e b) ↔ p a = p b := by
    rw [eq_comm (a := p a), hp.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
    change orbitProjection φ.range (e a) = orbitProjection φ.range (e b) ↔ _
    rw [orbitProjection_eq_iff]
    constructor
    · rintro ⟨⟨_, g, rfl⟩, hg⟩
      exact ⟨g, e.injective ((he g a).trans hg)⟩
    rintro ⟨g, rfl⟩
    exact ⟨⟨φ g, g, rfl⟩, (he _ _).symm⟩
  obtain ⟨s, hs⟩ := hp.surjective.hasRightInverse
  let k := r ∘ e ∘ s
  have hk : Bijective k := by
    constructor
    · intro a b h
      exact (hs a).symm.trans (((hr _ _).mp h).trans (hs b))
    intro z
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨a, rfl⟩ := e.surjective b
    exact ⟨p a, (hr _ _).mpr (hs _)⟩
  have hkl (x : X) : l (k x) = f x :=
    (congrFun hl _).trans ((congrFun hf (s x)).trans (congrArg f (hs x)))
  let i := Equiv.ofBijective k hk
  rw [← hd y]
  exact Nat.card_congr (Equiv.subtypeEquiv i fun x ↦ by
    change f x = y ↔ l (k x) = y
    rw [hkl])

end ComplexGeometry
