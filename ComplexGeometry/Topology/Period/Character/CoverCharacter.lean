module

public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation
public import ComplexGeometry.Topology.Period.Character.CoverPeriod
import ComplexGeometry.Topology.Covering.Deck.LiftedDeck

/-!
# Homology characters as endpoint differences on a universal cover

The potential is a set-theoretic function. Only the increments on
fibers matter, and they are prescribed by the covering monodromy.
-/

public section

open Function Set

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X T G : Type*} [TopologicalSpace X] [TopologicalSpace T]
  [Group G] [MulAction G T] {p : T → X}

/-- Choose a point over each base point and read the deck coordinate. -/
theorem exists_cover_coordinate (hp : IsQuotientCoveringMap p G) :
    ∃ c : T → G, ∀ g : G, ∀ t, c (g • t) = g * c t := by
  choose s hs using hp.surjective
  choose c hc using fun t ↦ (existsUnique_smul_of_quotient hp (s (p t)) t (hs (p t))).exists
  refine ⟨c, fun g t ↦ ?_⟩
  apply hp.isCancelSMul.right_cancel' _ _ (s (p t))
  rw [mul_smul, hc]
  have h := hc (g • t)
  rw [hp.map_smul] at h
  exact h

theorem exists_potential_of_simplyConnected [SimplyConnectedSpace T]
    (hp : IsQuotientCoveringMap p G) (L : FirstHomology X →+ R) :
    ∃ u : T → R, IsCoverPeriod hp.isCoveringMap u L ∧
      ∀ g : G, ∃ r : R, ∀ t, u (g • t) = r + u t := by
  let := hp.surjective.pathConnectedSpace hp.continuous
  obtain ⟨o⟩ := (inferInstance : Nonempty T)
  let e : p ⁻¹' {p o} := ⟨o,rfl⟩
  let α := hp.fundamentalGroupEquiv e
  let χ := (L.toMultiplicative.comp (hurewicz (p o))).comp α.symm.toMonoidHom
  obtain ⟨c,hc⟩ := exists_cover_coordinate hp
  let u := fun t ↦ (χ (MulOpposite.op (c t))).toAdd
  have hu (g : G) (t : T) : u (g • t) = (χ (MulOpposite.op g)).toAdd + u t := by
    change (χ (MulOpposite.op (c (g • t)))).toAdd = _
    rw [hc,MulOpposite.op_mul,map_mul,add_comm]
    rfl
  have hs : ∀ g : G, ∃ r : R, ∀ t, u (g • t) = r + u t := fun g ↦ ⟨_,hu g⟩
  obtain ⟨M,hM,_⟩ := existsUnique_cover_period hp hs
  have h : M = L := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,ha⟩ := (isAbelianization_hurewicz (p o)).surjective (Multiplicative.ofAdd x)
    have ha' : (hurewicz (p o) a).toAdd = x := congrArg Multiplicative.toAdd ha
    rw [← ha',hM (p o) e,← hp.unop_fundamentalGroupToMulOpposite_smul,hu,add_sub_cancel_right]
    change L (hurewicz (p o) (α.symm (α a))).toAdd = _
    rw [α.symm_apply_apply]
  exact ⟨u,h ▸ hM,hs⟩

end ComplexGeometry
