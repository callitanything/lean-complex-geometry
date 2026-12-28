module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Manifold.Modification.ProperDominant

/-!
# Recognizing an explicit family of analytic components

A connected manifold parametrizing a closed analytic set witnesses
irreducibility. A finite cover by incomparable irreducible subsets
recovers the entire set of components.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {S T : Set M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem IsAnalyticSubset.irreducible_of_range {F : Type*} {N : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ, F) ∞ N] [ConnectedSpace N]
    {p : N → M} (h : IsAnalyticSubset E S)
    (hp : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) (he : range p = S) :
    IsIrreducibleAnalyticSubset E S := by
  refine ⟨h, ?_, ?_⟩
  · obtain ⟨y, _⟩ := (isConnected_univ : IsConnected (Set.univ : Set N)).nonempty
    rw [← he]
    exact ⟨p y, y, rfl⟩
  · intro A B ha hb hcover
    have hpa := ha.preimage hp
    have hpb := hb.preimage hp
    by_cases hA : p ⁻¹' A = univ
    · left
      intro y hy
      obtain ⟨x, rfl⟩ := he.symm ▸ hy
      exact (Set.eq_univ_iff_forall.mp hA) x
    · by_cases hB : p ⁻¹' B = univ
      · right
        intro y hy
        obtain ⟨x, rfl⟩ := he.symm ▸ hy
        exact (Set.eq_univ_iff_forall.mp hB) x
      · obtain ⟨x, hxA, hxB⟩ := (hpa.dense_compl hA).exists_mem_open
          hpb.isClosed.isOpen_compl (Set.nonempty_compl.mpr hB)
        have hxS : p x ∈ S := he ▸ mem_range_self x
        rcases hcover hxS with hxa | hxb
        · exact (hxA hxa).elim
        · exact (hxB hxb).elim

theorem analyticComponents_eq_range {I : Type*} [Finite I] {A : I → Set M}
    (ha : ∀ i, IsIrreducibleAnalyticSubset E (A i))
    (hsep : ∀ i j, A i ⊆ A j → i = j) (he : (⋃ i, A i) = Z) :
    analyticComponents E Z = range A := by
  classical
  have hAZ (i : I) : A i ⊆ Z := by
    intro x hx
    rw [← he]
    exact mem_iUnion.mpr ⟨i, hx⟩
  have hchoose {S : Set M} (hs : IsIrreducibleAnalyticSubset E S) (hSZ : S ⊆ Z) :
      ∃ i, S ⊆ A i := by
    obtain ⟨i, _, hi⟩ := hs.exists_subset_of_finite_cover (t := Set.univ)
      Set.finite_univ (fun i _ ↦ (ha i).analytic) (by simpa using he.symm ▸ hSZ)
    exact ⟨i, hi⟩
  ext S
  constructor
  · intro hS
    obtain ⟨i, hi⟩ := hchoose hS.1.1 hS.1.2
    have hrev : A i ⊆ S := hS.2 ⟨ha i, hAZ i⟩ hi
    exact ⟨i, Set.Subset.antisymm hrev hi⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨ha i, hAZ i⟩, ?_⟩
    intro T hT hiT
    obtain ⟨j, hj⟩ := hchoose hT.1 hT.2
    have hij : i = j := hsep i j (hiT.trans hj)
    subst j
    exact hj

theorem analyticComponents_union (hs : IsIrreducibleAnalyticSubset E S)
    (ht : IsIrreducibleAnalyticSubset E T) (hne : ¬ S ⊆ T) (hne' : ¬ T ⊆ S) :
    analyticComponents E (S ∪ T) = {S, T} := by
  let A : Bool → Set M := fun b ↦ if b then S else T
  have hA : ∀ i, IsIrreducibleAnalyticSubset E (A i) := by
    intro i
    cases i <;> simp [A, hs, ht]
  have hsep : ∀ i j, A i ⊆ A j → i = j := by
    intro i j hij
    cases i <;> cases j <;> simp_all [A]
  have he : (⋃ i, A i) = S ∪ T := by
    ext x
    simp [A, Bool.exists_bool, or_comm]
  rw [analyticComponents_eq_range hA hsep he]
  ext x
  simp [A, or_comm]

end ComplexGeometry
