module

public import ComplexGeometry.Algebra.IntersectionMatrix.ArmCover
public import Mathlib.Algebra.GCDMonoid.Finset
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedDegree
import ComplexGeometry.Algebra.IntersectionMatrix.BalancedGraph
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

/-! # Lengths and weights of descending arms -/

@[expose] public noncomputable section

open Function SimpleGraph
open scoped Classical
namespace ComplexGeometry.IntersectionMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

include hbal in
/-- At a vertex of degree two, the neighbor weights sum to twice its weight. -/
theorem two_neighbor_eq_of_degree_two {v a b : V} (ha : G.Adj v a)
    (hb : G.Adj v b) (hab : a ≠ b) (hdeg : G.degree v = 2) :
    w a + w b = 2 * w v := by
  classical
  have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    apply (G.mem_neighborFinset v t).mpr
    rcases ht with he | he
    · exact he.symm ▸ ha
    · exact he.symm ▸ hb
  have heq : ({a,b} : Finset V) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_neighborFinset_eq_degree,hdeg]
    simp [hab]
  rw [balance_sum_neighbors G w hbal v, ← heq]
  simp [hab]

private theorem bounded_arithmetic_sequence (f : ℕ → ℕ) (d n : ℕ)
    (h0 : f 0 = d) (h1 : f 1 = 2 * d)
    (hrec : ∀ i, i + 2 ≤ n → f i + f (i + 2) = 2 * f (i + 1)) :
    ∀ i, i ≤ n → f i = (i + 1) * d := by
  have hp : ∀ i, i + 1 ≤ n → f i = (i + 1) * d ∧ f (i + 1) = (i + 2) * d := by
    intro i
    induction i with
    | zero => intro _; simpa using And.intro h0 h1
    | succ i ih =>
      intro hi
      have ih' := ih (by omega)
      constructor
      · simpa [Nat.add_assoc] using ih'.2
      · have hr := hrec i (by omega)
        rw [ih'.1, ih'.2] at hr
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul] at *
        omega
  intro i hi
  by_cases hzero : i = 0
  · subst i; simpa using h0
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hj := hp j (by omega)
    simpa [Nat.add_assoc] using hj.2

include hbal in
/-- At distance k from the leaf along the rooted arm, the weight is k+1
times the leaf weight. -/
theorem DescendingArm.weight_at_distance_from_leaf {root : V} (A : DescendingArm G w root)
    (hpos : ∀ v, 0 < w v) (k : ℕ) (hk : k ≤ A.path.length + 1) :
    w ((SimpleGraph.Walk.cons A.root_adj A.path).reverse.getVert k) = (k + 1) * w A.finish := by
  classical
  let p := SimpleGraph.Walk.cons A.root_adj A.path
  let q := p.reverse
  have hpath : q.IsPath := (DescendingArm.rooted_isPath G w A).reverse
  have hlen : 1 ≤ q.length := by simp [q,p]
  have hadj : G.Adj A.finish (q.getVert 1) := by
    simpa only [SimpleGraph.Walk.getVert_zero, Nat.zero_add] using
      q.adj_getVert_succ (i := 0) (by omega)
  have hleaf : ∀ t, G.Adj A.finish t → t = q.getVert 1 := by
    obtain ⟨u,hu,huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp A.leaf_degree
    intro t ht
    exact (huniq t ht).trans (huniq _ hadj).symm
  have h1 : w (q.getVert 1) = 2 * w A.finish :=
    ((twice_eq_neighbor_iff_leaf G w hbal hpos hadj).mpr hleaf).symm
  have hrec (i : ℕ) (hi : i + 2 ≤ q.length) :
      w (q.getVert i) + w (q.getVert (i + 2)) = 2 * w (q.getVert (i + 1)) := by
    have hadj₁ := (q.adj_getVert_succ (i := i) (by omega)).symm
    have hadj₂ : G.Adj (q.getVert (i + 1)) (q.getVert (i + 2)) := by
      simpa [Nat.add_assoc] using q.adj_getVert_succ (i := i + 1) (by omega)
    have hne : q.getVert i ≠ q.getVert (i + 2) := by
      intro he
      have he' := hpath.getVert_injOn (show i ∈ Set.Iic q.length by simp; omega)
        (show i + 2 ∈ Set.Iic q.length by simp; omega) he
      omega
    have hnotstart : q.getVert (i + 1) ≠ A.finish := by
      intro he
      have he' := (hpath.getVert_eq_start_iff (i := i + 1) (by omega)).mp he
      omega
    have hnotend : q.getVert (i + 1) ≠ root := by
      intro he
      have he' := (hpath.getVert_eq_end_iff (i := i + 1) (by omega)).mp he
      omega
    have hmem : q.getVert (i + 1) ∈ A.path.support := by
      have hm := q.getVert_mem_support (i + 1)
      simp only [q,p,SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
        List.mem_reverse, List.mem_cons] at hm
      rcases hm with hm | hm
      · exact (hnotend hm).elim
      · exact hm
    have hdeg := A.interior_degree _ hmem hnotstart
    exact two_neighbor_eq_of_degree_two G w hbal hadj₁ hadj₂ hne hdeg
  have hseq := bounded_arithmetic_sequence (fun i ↦ w (q.getVert i)) (w A.finish) q.length
    (by simp [q,p]) h1 hrec
  apply hseq k
  simpa [q,p] using hk

include hbal in
/-- The root weight is the leaf weight times the number of rooted-path
vertices. -/
theorem DescendingArm.root_start_weight_eq_length_mul {root : V} (A : DescendingArm G w root)
    (hpos : ∀ v, 0 < w v) : w root = (A.path.length + 2) * w A.finish ∧
      w A.start = (A.path.length + 1) * w A.finish ∧
      ∀ t ∈ A.path.support, w A.finish ∣ w t := by
  classical
  let p := SimpleGraph.Walk.cons A.root_adj A.path
  let q := p.reverse
  have hseq (k : ℕ) (hk : k ≤ q.length) : w (q.getVert k) = (k + 1) * w A.finish := by
    apply DescendingArm.weight_at_distance_from_leaf G w hbal A hpos k
    simpa [q,p] using hk
  constructor
  · have he := hseq q.length le_rfl
    rw [SimpleGraph.Walk.getVert_length] at he
    simpa [q,p,SimpleGraph.Walk.length_cons, Nat.add_assoc] using he
  · constructor
    · have he := hseq A.path.length (by simp [q,p])
      have hget : q.getVert A.path.length = A.start := by
        change p.reverse.getVert A.path.length = A.start
        rw [SimpleGraph.Walk.getVert_reverse]
        simp [p, SimpleGraph.Walk.length_cons]
      simpa [hget] using he
    · intro t ht
      have htq : t ∈ q.support := by simp [q,p,ht]
      obtain ⟨k,hk,hkle⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp htq
      have he := hseq k hkle
      rw [hk] at he
      rw [he]
      exact dvd_mul_left _ _

include hbal in
/-- Every arm weight is determined by the root weight, the arm length and
the distance from its leaf. -/
theorem DescendingArm.weight_from_root_and_length {root : V} (A : DescendingArm G w root)
    (hpos : ∀ v, 0 < w v) (k : ℕ) (hk : k ≤ A.path.length + 1) :
    w ((SimpleGraph.Walk.cons A.root_adj A.path).reverse.getVert k) =
      (k + 1) * (w root / (A.path.length + 2)) := by
  have hr := (DescendingArm.root_start_weight_eq_length_mul G w hbal A hpos).1
  have hd : w root / (A.path.length + 2) = w A.finish := by
    rw [hr, Nat.mul_div_cancel_left _ (by omega)]
  rw [hd]
  exact DescendingArm.weight_at_distance_from_leaf G w hbal A hpos k hk

include hbal in
/-- In a three-arm graph the root weight is the sum of the leaf weights. -/
theorem three_arm_leaf_weights_sum {root : V} (hpos : ∀ v, 0 < w v)
    (A B C : DescendingArm G w root) (hdeg : G.degree root = 3)
    (hab : A.start ≠ B.start) (hac : A.start ≠ C.start) (hbc : B.start ≠ C.start) :
    w root = w A.finish + w B.finish + w C.finish := by
  classical
  have hroot (T : DescendingArm G w root) : w T.start + w T.finish = w root := by
    obtain ⟨hr, hs, _⟩ := DescendingArm.root_start_weight_eq_length_mul G w hbal T hpos
    simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul] at hr hs
    omega
  have hsub : ({A.start,B.start,C.start} : Finset V) ⊆ G.neighborFinset root := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    apply (G.mem_neighborFinset root t).mpr
    rcases ht with he | he | he
    · exact he.symm ▸ A.root_adj
    · exact he.symm ▸ B.root_adj
    · exact he.symm ▸ C.root_adj
  have heq : ({A.start,B.start,C.start} : Finset V) = G.neighborFinset root := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_neighborFinset_eq_degree,hdeg,
      Finset.card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩]
  have hsum := balance_sum_neighbors G w hbal root
  rw [← heq] at hsum
  simp [hab,hac,hbc] at hsum
  have hA := hroot A
  have hB := hroot B
  have hC := hroot C
  omega


private theorem factor_dvd_of_eq_multiples {W d l K k : ℕ} (hk : 0 < k) (hdiv : k ∣ K)
    (h₁ : W = K * d) (h₂ : W = k * l) : d ∣ l := by
  obtain ⟨m,hm⟩ := hdiv
  have he : k * (m * d) = k * l := by rw [← Nat.mul_assoc, ← hm, ← h₁, h₂]
  have he' := Nat.eq_of_mul_eq_mul_left hk he
  rw [← he']
  exact dvd_mul_left _ _

include hbal in
private theorem three_arm_primitive_root {root : V} (hpos : ∀ v, 0 < w v)
    (A B C T : DescendingArm G w root) (K : ℕ)
    (hK : T.path.length + 2 = K)
    (hA : A.path.length + 2 ∣ K) (hB : B.path.length + 2 ∣ K)
    (hC : C.path.length + 2 ∣ K)
    (hcover : ∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support)
    (hprimitive : Finset.univ.gcd w = 1) : w root = K := by
  have hrootT := (DescendingArm.root_start_weight_eq_length_mul G w hbal T hpos).1
  rw [hK] at hrootT
  have hleaf (S : DescendingArm G w root) (hd : S.path.length + 2 ∣ K) :
      w T.finish ∣ w S.finish := by
    apply factor_dvd_of_eq_multiples (by omega : 0 < S.path.length + 2) hd hrootT
    exact (DescendingArm.root_start_weight_eq_length_mul G w hbal S hpos).1
  have hdA := hleaf A hA
  have hdB := hleaf B hB
  have hdC := hleaf C hC
  have hdall : w T.finish ∣ Finset.univ.gcd w := Finset.dvd_gcd (fun t _ ↦ by
    rcases hcover t with rfl | ht | ht | ht
    · rw [hrootT]; exact dvd_mul_left _ _
    · exact dvd_trans hdA ((DescendingArm.root_start_weight_eq_length_mul G w hbal A hpos).2.2 t ht)
    · exact dvd_trans hdB ((DescendingArm.root_start_weight_eq_length_mul G w hbal B hpos).2.2 t ht)
    · exact dvd_trans hdC ((DescendingArm.root_start_weight_eq_length_mul G w hbal C hpos).2.2 t ht))
  rw [hprimitive] at hdall
  have hone := Nat.dvd_one.mp hdall
  simpa [hone] using hrootT

include hbal in
theorem three_arm_root_of_max_denominator {root : V} (hpos : ∀ v, 0 < w v)
    (A B C : DescendingArm G w root) (K : ℕ)
    (hmem : K ∈ [A.path.length + 2,B.path.length + 2,C.path.length + 2])
    (hA : A.path.length + 2 ∣ K) (hB : B.path.length + 2 ∣ K)
    (hC : C.path.length + 2 ∣ K)
    (hcover : ∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support)
    (hprimitive : Finset.univ.gcd w = 1) : w root = K := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · exact three_arm_primitive_root G w hbal hpos A B C A K h.symm hA hB hC hcover hprimitive
  · exact three_arm_primitive_root G w hbal hpos A B C B K h.symm hA hB hC hcover hprimitive
  · exact three_arm_primitive_root G w hbal hpos A B C C K h.symm hA hB hC hcover hprimitive



theorem three_arm_card {root : V} (A B C : DescendingArm G w root)
    (hAB : A.path.support.Disjoint B.path.support)
    (hAC : A.path.support.Disjoint C.path.support)
    (hBC : B.path.support.Disjoint C.path.support)
    (hcover : ∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support) :
    Fintype.card V = A.path.length + B.path.length + C.path.length + 4 := by
  classical
  let S := A.path.support.toFinset
  let T := B.path.support.toFinset
  let U := C.path.support.toFinset
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact List.disjoint_left.mp hAB (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have hSU : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact List.disjoint_left.mp hAC (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have hTU : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact List.disjoint_left.mp hBC (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have hroot : root ∉ S ∪ T ∪ U := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨fun h ↦ (Nat.lt_irrefl _) (A.root_greater root (List.mem_toFinset.mp h)),
      fun h ↦ (Nat.lt_irrefl _) (B.root_greater root (List.mem_toFinset.mp h))⟩,
      fun h ↦ (Nat.lt_irrefl _) (C.root_greater root (List.mem_toFinset.mp h))⟩
  have huniv : (Finset.univ : Finset V) = insert root (S ∪ T ∪ U) := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    simpa [S,T,U,or_assoc] using hcover t
  have hcardS : S.card = A.path.length + 1 := by
    rw [show S = A.path.support.toFinset from rfl,
      List.toFinset_card_of_nodup A.path_simple.support_nodup, A.path.length_support]
  have hcardT : T.card = B.path.length + 1 := by
    rw [show T = B.path.support.toFinset from rfl,
      List.toFinset_card_of_nodup B.path_simple.support_nodup, B.path.length_support]
  have hcardU : U.card = C.path.length + 1 := by
    rw [show U = C.path.support.toFinset from rfl,
      List.toFinset_card_of_nodup C.path_simple.support_nodup, C.path.length_support]
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hroot,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSU,hTU⟩),
    Finset.card_union_of_disjoint hST, hcardS,hcardT,hcardU]
  omega


/-- The root is a maximum of the weights when three descending arms cover. -/
theorem three_arm_root_max {root : V} (A B C : DescendingArm G w root)
    (hcover : ∀ t, t = root ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support) :
    ∀ t, w t ≤ w root := by
  intro t
  rcases hcover t with rfl | ht | ht | ht
  · exact le_rfl
  · exact Nat.le_of_lt (A.root_greater t ht)
  · exact Nat.le_of_lt (B.root_greater t ht)
  · exact Nat.le_of_lt (C.root_greater t ht)

end ComplexGeometry.IntersectionMatrix
