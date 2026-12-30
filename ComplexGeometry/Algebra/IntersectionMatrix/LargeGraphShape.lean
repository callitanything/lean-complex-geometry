module

public import ComplexGeometry.Algebra.IntersectionMatrix.ArmLengths
public import ComplexGeometry.Algebra.IntersectionMatrix.EqualCard

/-! # Geometric data for the large reducible fibre graph cases -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

/-- The possible graph kinds for a reducible fibre with at least four components. -/
inductive LargeGraphKind
  | cycle (n : ℕ)
  | star (n : ℕ)
  | ivStar
  | iiiStar
  | iiStar
  deriving DecidableEq

/-- The number of vertices associated to a graph kind. -/
def LargeGraphKind.componentCount : LargeGraphKind → ℕ
  | .cycle n => n
  | .star n => n + 5
  | .ivStar => 7
  | .iiiStar => 8
  | .iiStar => 9

/-- The largest primitive weight associated to a graph kind. -/
def LargeGraphKind.maximumWeight : LargeGraphKind → ℕ
  | .cycle _ => 1
  | .star _ => 2
  | .ivStar => 3
  | .iiiStar => 4
  | .iiStar => 6

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)

/-- A spanning cycle containing all edges, with constant primitive weight. -/
def CycleGraphData : Prop :=
  (∀ i, w i = 1) ∧
  ∃ (i : V) (q : G.Walk i i), q.IsCycle ∧ (∀ j, j ∈ q.support) ∧
    ∀ j k, G.Adj j k ↔ q.toSubgraph.Adj j k

/-- A degree-four centre with four leaves. -/
def FourStarGraphData : Prop :=
  ∃ i, G.degree i = 4 ∧ w i = 2 ∧
    ∀ j, j = i ∨ (G.Adj i j ∧ w j = 1 ∧ ∀ k, G.Adj j k → k = i)

/-- A weight-two backbone with two weight-one leaves at each endpoint. -/
def BackboneGraphData (n : ℕ) : Prop :=
  ∃ root : V, w root = 2 ∧
    let s := {v | w v = w root}
    let H := G.induce s
    let r : s := ⟨root,rfl⟩
    ∃ (z : s) (q : H.Walk r z), q.IsPath ∧ r ≠ z ∧ q.length = n ∧
      (∀ x, x ∈ q.support) ∧ (∀ x y, H.Adj x y ↔ q.toSubgraph.Adj x y) ∧
      (∀ v : s, G.degree v.val = 3 ↔ v = r ∨ v = z) ∧
      (∀ x, (w x = 2) ∨ (w x = 1 ∧ ∃ y, G.Adj x y ∧
        (y = root ∨ y = z.val) ∧ ∀ t, G.Adj x t → t = y)) ∧
      ∀ v : s, (v = r ∨ v = z) →
        ∃ b c d, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          G.Adj v.val b ∧ G.Adj v.val c ∧ G.Adj v.val d ∧
          w b = 2 ∧ w c = 1 ∧ w d = 1 ∧
          (∀ t, G.Adj c t → t = v.val) ∧ (∀ t, G.Adj d t → t = v.val) ∧
          ∀ t, G.Adj v.val t → t = b ∨ t = c ∨ t = d

/-- Three disjoint arms with prescribed lengths and all their weights. -/
def ThreeArmGraphData (lengths : List ℕ) (M : ℕ) : Prop :=
  ∃ root : V, G.degree root = 3 ∧ w root = M ∧
  ∃ A B C : DescendingArm G w root,
    A.start ≠ B.start ∧ A.start ≠ C.start ∧ B.start ≠ C.start ∧
    A.path.support.Disjoint B.path.support ∧ A.path.support.Disjoint C.path.support ∧
    B.path.support.Disjoint C.path.support ∧
    (∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support) ∧
    (∀ x ∈ A.path.support, ∀ y ∈ B.path.support, ¬G.Adj x y) ∧
    (∀ x ∈ A.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) ∧
    (∀ x ∈ B.path.support, ∀ y ∈ C.path.support, ¬G.Adj x y) ∧
    [A.path.length + 2,B.path.length + 2,C.path.length + 2].Perm lengths ∧
    ∀ T : DescendingArm G w root, (T = A ∨ T = B ∨ T = C) →
      ∀ k, k ≤ T.path.length + 1 →
        w ((SimpleGraph.Walk.cons T.root_adj T.path).reverse.getVert k) =
          (k + 1) * (M / (T.path.length + 2))

/-- If three arms cover the vertices, their rooted walks contain every edge. -/
theorem three_arms_edges {root : V} (A B C : DescendingArm G w root)
    (hcover : ∀ t, t = root ∨ t ∈ A.path.support ∨
      t ∈ B.path.support ∨ t ∈ C.path.support) (x y : V) :
    G.Adj x y ↔
      (SimpleGraph.Walk.cons A.root_adj A.path).toSubgraph.Adj x y ∨
      (SimpleGraph.Walk.cons B.root_adj B.path).toSubgraph.Adj x y ∨
      (SimpleGraph.Walk.cons C.root_adj C.path).toSubgraph.Adj x y := by
  constructor
  · intro hxy
    rcases hcover x with hx | hx | hx | hx
    · subst x
      rcases hcover y with hy | hy | hy | hy
      · exact (hxy.ne hy.symm).elim
      · exact .inl ((A.rooted_edge_of_adj G w hy hxy.symm).symm)
      · exact .inr (.inl ((B.rooted_edge_of_adj G w hy hxy.symm).symm))
      · exact .inr (.inr ((C.rooted_edge_of_adj G w hy hxy.symm).symm))
    · exact .inl (A.rooted_edge_of_adj G w hx hxy)
    · exact .inr (.inl (B.rooted_edge_of_adj G w hx hxy))
    · exact .inr (.inr (C.rooted_edge_of_adj G w hx hxy))
  · rintro (h | h | h)
    · exact (SimpleGraph.Walk.cons A.root_adj A.path).toSubgraph.adj_sub h
    · exact (SimpleGraph.Walk.cons B.root_adj B.path).toSubgraph.adj_sub h
    · exact (SimpleGraph.Walk.cons C.root_adj C.path).toSubgraph.adj_sub h

/-- Intrinsic numerical invariants and the full graph data for a graph kind. -/
def LargeGraphShape (kind : LargeGraphKind) : Prop :=
  Fintype.card V = kind.componentCount ∧
  (∃ i, w i = kind.maximumWeight) ∧ (∀ i, w i ≤ kind.maximumWeight) ∧
  match kind with
  | .cycle n => 4 ≤ n ∧ CycleGraphData G w
  | .star 0 => FourStarGraphData G w
  | .star (n + 1) => BackboneGraphData G w (n + 1)
  | .ivStar => ThreeArmGraphData G w [3,3,3] 3
  | .iiiStar => ThreeArmGraphData G w [2,4,4] 4
  | .iiStar => ThreeArmGraphData G w [2,3,6] 6

/-- Vertex count and maximum weight determine the graph kind. -/
theorem LargeGraphKind.eq_of_invariants {a b : LargeGraphKind}
    (hc : a.componentCount = b.componentCount) (hw : a.maximumWeight = b.maximumWeight) :
    a = b := by
  cases a <;> cases b <;> simp_all [componentCount, maximumWeight]

/-- A graph has at most one of the above kinds. -/
theorem LargeGraphShape.unique {a b : LargeGraphKind}
    (ha : LargeGraphShape G w a) (hb : LargeGraphShape G w b) : a = b := by
  obtain ⟨hca,⟨x,hx⟩,hmaxa,_⟩ := ha
  obtain ⟨hcb,⟨y,hy⟩,hmaxb,_⟩ := hb
  apply LargeGraphKind.eq_of_invariants (hca.symm.trans hcb)
  apply Nat.le_antisymm
  · simpa [hx] using hmaxb x
  · simpa [hy] using hmaxa y

end ComplexGeometry.IntersectionMatrix
