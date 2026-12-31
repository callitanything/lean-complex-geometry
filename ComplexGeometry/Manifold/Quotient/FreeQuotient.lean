module

public import TauCeti.Geometry.Manifold.Instances.Quotient
public import ComplexGeometry.Manifold.Covering.Lift.LocalLift
public import ComplexGeometry.Topology.Covering.Deck.DeckAction

/-!
# Quotients by free properly discontinuous holomorphic actions

The projection is a local biholomorphism with simply transitive action on
every fiber. A connected total space identifies the group with the deck group.
-/

@[expose] public noncomputable section

open Function TauCeti
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {X : Type*} [TopologicalSpace X] (G : Type*) [Group G] [MulAction G X]

/-- The projection to the orbit space. -/
abbrev orbitProjection : X → MulAction.orbitRel.Quotient G X :=
  Quotient.mk (MulAction.orbitRel G X)

omit [TopologicalSpace X] in
theorem orbitProjection_smul (g : G) (x : X) :
    orbitProjection G (g • x) = orbitProjection G x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

omit [TopologicalSpace X] in
theorem orbitProjection_eq_iff {x y : X} :
    orbitProjection G x = orbitProjection G y ↔ ∃ g : G, g • x = y := by
  constructor
  · intro h
    exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h.symm))
  · rintro ⟨g, rfl⟩
    exact (orbitProjection_smul G g x).symm

variable [IsCancelSMul G X]

omit [TopologicalSpace X] in
theorem existsUnique_smul_of_orbitProjection (x y : X)
    (he : orbitProjection G x = orbitProjection G y) : ∃! g : G, g • x = y := by
  obtain ⟨g, hg⟩ := (orbitProjection_eq_iff G).mp he
  exact ⟨g, hg, fun g' hg' ↦ IsCancelSMul.right_cancel' g' g x (hg'.trans hg.symm)⟩

omit [TopologicalSpace X] in
theorem card_fiber_orbitProjection (y : MulAction.orbitRel.Quotient G X) :
    Nat.card {x // orbitProjection G x = y} = Nat.card G := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  let e : G → {z // orbitProjection G z = orbitProjection G x} :=
    fun g ↦ ⟨g • x, orbitProjection_smul G g x⟩
  have h : Bijective e := by
    refine ⟨fun a b hab ↦ IsCancelSMul.right_cancel' a b x (congrArg Subtype.val hab), ?_⟩
    intro z
    obtain ⟨g, hg⟩ := (orbitProjection_eq_iff G).mp z.property.symm
    exact ⟨g, Subtype.ext hg⟩
  exact Nat.card_congr (Equiv.ofBijective e h).symm

variable [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X]
  [T2Space X] [LocallyCompactSpace X]

theorem isCoveringMap_orbitProjection : IsCoveringMap (orbitProjection G (X := X)) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := X)).isCoveringMap

def orbitDeckEquiv [ConnectedSpace X] : G ≃* deck (orbitProjection G (X := X)) :=
  MulEquiv.ofBijective (toDeck (orbitProjection_smul G))
    (bijective_toDeck (isCoveringMap_orbitProjection G) (orbitProjection_smul G)
      (existsUnique_smul_of_orbitProjection G))

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [ChartedSpace E X] [IsManifold 𝓘(𝕜, E) ∞ X] [ContMDiffConstSMul 𝓘(𝕜, E) ∞ G X]

theorem isLocalDiffeomorph_orbitProjection :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (orbitProjection G (X := X)) :=
  isLocalDiffeomorph_quotientMk

theorem isLocalDiffeomorph_smul_of_quotient (g : G) :
    IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (fun x : X ↦ g • x) :=
  isLocalDiffeomorph_of_lift (isLocalDiffeomorph_orbitProjection G)
    (isLocalDiffeomorph_orbitProjection G) (continuous_const_smul g)
    (funext (orbitProjection_smul G g))

end ComplexGeometry
