module

public import ComplexGeometry.Algebra.IntersectionMatrix.LargeGraphShape
import ComplexGeometry.Surface.Elliptic.Component.ArmOrbifold
public import Mathlib.Algebra.GCDMonoid.Finset
import ComplexGeometry.Algebra.IntersectionMatrix.ArmLengths
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedClassification
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedDegree
import ComplexGeometry.Algebra.IntersectionMatrix.EqualCard
import Mathlib.Data.Rat.Floor

/-! # Classification of positive balanced graphs with at least four vertices -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
/-- Every connected primitive positive balanced graph with at least four vertices has one of the listed shapes. -/
theorem exists_large_graph_shape (hpos : ∀ v, 0 < w v) (hconn : G.Connected)
    (hprimitive : Finset.univ.gcd w = 1) (hcard : 4 ≤ Fintype.card V) :
    ∃ kind, LargeGraphShape G w kind := by
  classical
  have hn : Nonempty V := hconn.nonempty
  let : Nonempty V := hn
  obtain ⟨v₀⟩ := hn
  by_cases htwo : ∀ v, G.degree v ≤ 2
  · have hall (v : V) : w v = 1 :=
      primitive_weights_one_of_degree_le_two G w hbal hpos htwo hconn hprimitive v
    have hreg (v : V) : G.degree v = 2 := degree_two_of_degree_le_two G w hbal hpos htwo v
    obtain ⟨v,p,hp,hspan⟩ := exists_spanning_cycle_of_degree_two G hconn hreg
    have hedge := cycle_spanning_edges_of_degree_le_two G hconn htwo p hp
    refine ⟨.cycle (Fintype.card V), ?_⟩
    exact ⟨rfl,⟨v₀,hall v₀⟩,fun v ↦ (hall v).le,hcard,hall,v,p,hp,hspan,hedge⟩
  · push Not at htwo
    obtain ⟨root,hroot⟩ := htwo
    have hroot3 : 3 ≤ G.degree root := by omega
    have hroot4 := degree_le_four G w hbal hpos root
    by_cases hdeg4 : G.degree root = 4
    · have hstar := degree_four_graph_is_star G w hbal hpos hconn root hdeg4
      obtain ⟨hwroot,hwleaf⟩ := degree_four_primitive_weights G w hbal hpos hconn hprimitive root hdeg4
      have hcount : Fintype.card V = 5 := by
        have hnot : root ∉ G.neighborFinset root := by simp
        have huniv : (Finset.univ : Finset V) = insert root (G.neighborFinset root) := by
          ext x
          simp only [Finset.mem_univ,Finset.mem_insert,mem_neighborFinset,true_iff]
          exact hstar x
        rw [← Finset.card_univ,huniv,Finset.card_insert_of_notMem hnot,
          card_neighborFinset_eq_degree,hdeg4]
      have hmax (v : V) : w v ≤ 2 := by
        rcases hstar v with rfl | hv
        · omega
        · have := hwleaf v hv; omega
      refine ⟨.star 0, ?_⟩
      refine ⟨by simpa [LargeGraphKind.componentCount] using hcount,
        ⟨root,hwroot⟩,hmax,root,hdeg4,hwroot,?_⟩
      intro v
      rcases hstar v with h | hv
      · exact .inl h
      · exact .inr ⟨hv,hwleaf v hv,(degree_four_neighbors_are_leaves G w hbal hpos root hdeg4 hv).2⟩
    · have hdeg3 : G.degree root = 3 := by omega
      by_cases heq : ∃ a, G.Adj root a ∧ w a = w root
      · obtain ⟨a,ha,he⟩ := heq
        obtain ⟨hwroot,z,p,hp,hne,hspan,hedges,hbranch,hweights,hends,hcount⟩ :=
          equal_edge_primitive_card G w hbal hpos hconn ha he hroot3 hprimitive
        have hpositive : 0 < p.length := by
          apply Walk.not_nil_iff_lt_length.mp
          intro hn
          exact hne hn.eq
        cases hn : p.length with
        | zero => omega
        | succ n =>
          have hmax (v : V) : w v ≤ 2 := by
            rcases hweights v with h | ⟨h,_⟩ <;> omega
          refine ⟨.star (n + 1), ?_⟩
          refine ⟨?_,⟨root,hwroot⟩,hmax,root,hwroot,z,p,hp,hne,?_,hspan,hedges,hbranch,hweights,hends⟩
          · simpa [LargeGraphKind.componentCount,hn,Nat.add_assoc] using hcount
          · simp [hn]
      · have hstrict (a : V) (ha : G.Adj root a) : w a < w root := by
          have hle := weight_le_of_degree_ge_three G w hbal ha hroot3
          have hn : w a ≠ w root := fun he ↦ heq ⟨a,ha,he⟩
          omega
        obtain ⟨A,B,C,hab,hac,hbc,hAB,hAC,hBC,hcov,heAB,heAC,heBC⟩ :=
          three_strict_arms_cover G w hbal hconn root hdeg3 hstrict
        have hmax := three_arm_root_max G w A B C hcov
        have hcases := three_arm_primitive_root_cases G w hbal hpos A B C hdeg3 hab hac hbc hcov hprimitive
        have hnum := three_arm_primitive_numerical_cases G w hbal hpos A B C hdeg3 hab hac hbc
          hAB hAC hBC hcov hprimitive
        have hdata (lengths : List ℕ) (M : ℕ) (hl : [A.path.length+2,B.path.length+2,C.path.length+2].Perm lengths)
            (hw : w root = M) : ThreeArmGraphData G w lengths M := by
          refine ⟨root,hdeg3,hw,A,B,C,hab,hac,hbc,hAB,hAC,hBC,hcov,heAB,heAC,heBC,hl,?_⟩
          intro T hT k hk
          rw [← hw]
          exact DescendingArm.weight_from_root_and_length G w hbal T hpos k hk
        rcases hcases with ⟨hl,hw⟩ | ⟨hl,hw⟩ | ⟨hl,hw⟩
        · have hc : Fintype.card V = 9 := by rcases hnum with h | h | h <;> omega
          refine ⟨.iiStar, ?_⟩
          exact ⟨hc,⟨root,hw⟩,fun v ↦ by change w v ≤ 6; have := hmax v; omega,hdata _ _ hl hw⟩
        · have hc : Fintype.card V = 8 := by rcases hnum with h | h | h <;> omega
          refine ⟨.iiiStar, ?_⟩
          exact ⟨hc,⟨root,hw⟩,fun v ↦ by change w v ≤ 4; have := hmax v; omega,hdata _ _ hl hw⟩
        · have hc : Fintype.card V = 7 := by rcases hnum with h | h | h <;> omega
          refine ⟨.ivStar, ?_⟩
          exact ⟨hc,⟨root,hw⟩,fun v ↦ by change w v ≤ 3; have := hmax v; omega,hdata _ _ (by simp [hl]) hw⟩

end ComplexGeometry.IntersectionMatrix
