module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Basic

/-!
# Recognizing the deck group of a connected cover

An action simply transitive on fibres gives the entire deck group. Lifts
from a connected space, when they exist, differ by a unique group element.
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [ContinuousConstSMul G X] {π : X → Y}
  (hπ : IsCoveringMap π) (hp : ∀ (g : G) x, π (g • x) = π x)
  (ht : ∀ x y, π x = π y → ∃! g : G, g • x = y)

/-- The action homomorphism for an action over the base. -/
def toDeck (hp : ∀ (g : G) x, π (g • x) = π x) : G →* deck π where
  toFun g := ⟨Homeomorph.smul g, funext (hp g)⟩
  map_one' := Subtype.ext (Homeomorph.ext (fun x ↦ one_smul G x))
  map_mul' a b := Subtype.ext (Homeomorph.ext (fun x ↦ mul_smul a b x))

include hπ hp ht in
theorem existsUnique_smul_lift {Z : Type*} [TopologicalSpace Z] [ConnectedSpace Z]
    {u v : Z → X} (hu : Continuous u) (hv : Continuous v) (he : π ∘ u = π ∘ v) :
    ∃! g : G, ∀ z, g • u z = v z := by
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  have hbase : π (u z₀) = π (v z₀) := congrFun he z₀
  obtain ⟨g, hg, huniq⟩ := ht (u z₀) (v z₀) hbase
  refine ⟨g, ?_, ?_⟩
  · have hc : Continuous (fun z ↦ g • u z) := (continuous_const_smul g).comp hu
    have hpull : π ∘ (fun z ↦ g • u z) = π ∘ v := by
      funext z
      exact (hp g (u z)).trans (congrFun he z)
    have hEq := hπ.eq_of_comp_eq hc hv hpull z₀ hg
    exact fun z ↦ congrFun hEq z
  · intro g' hg'
    exact huniq g' (hg' z₀)

include hπ hp ht in
theorem bijective_toDeck [ConnectedSpace X] : Bijective (toDeck hp) := by
  constructor
  · intro g k hEq
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have he := congrArg (fun t : deck π ↦ t • x) hEq
    change g • x = k • x at he
    obtain ⟨a, ha, huniq⟩ := ht x (g • x) (hp g x).symm
    exact (huniq g rfl).trans (huniq k he.symm).symm
  · intro t
    have he : π ∘ (id : X → X) = π ∘ (fun x ↦ t • x) := by
      funext x
      exact (deck.proj_smul t x).symm
    obtain ⟨g, hg, _⟩ := existsUnique_smul_lift hπ hp ht continuous_id
      (continuous_const_smul t) he
    refine ⟨g, ?_⟩
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    exact hg x

end ComplexGeometry
