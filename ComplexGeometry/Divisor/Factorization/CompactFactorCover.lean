module

public import ComplexGeometry.Divisor.Factorization.FactorCover

/-!
# Finite factorizations near a compact zero set

Choose the centres on the compact set itself. Every smaller neighbourhood
of the set then retains a centre for each weight in the original list.
-/

public section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {T : M → ℂ} {s : L.sections} {K : Set M}

theorem exists_finite_factorCover (hk : IsCompact K) (hne : K.Nonempty)
    (h : ∀ x ∈ K, ∃ P : FactorPatch T s, P.center = x) :
    ∃ V : Opens M, K ⊆ (V : Set M) ∧
      ∀ U : Opens M, K ⊆ (U : Set M) → U ≤ V →
        ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), Nonempty (FactorCover T s U I) := by
  classical
  choose P hP using fun x : K ↦ h x.val x.property
  have hcov : K ⊆ ⋃ z : K, ((P z).domain : Set M) := by
    intro x hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    simpa [hP] using (P ⟨x, hx⟩).mem_domain
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover
    (fun z : K ↦ ((P z).domain : Set M)) (fun z ↦ (P z).domain.isOpen) hcov
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hz, hxz⟩ := Set.mem_iUnion.mp hz
  let I := {z : K // z ∈ t}
  let : Fintype I := inferInstance
  let : Nonempty I := ⟨⟨z, hz⟩⟩
  let V : Opens M := ⨆ q : I, (P q.val).domain
  have hKV : K ⊆ (V : Set M) := by
    intro y hy
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (ht hy)
    obtain ⟨hq, hyq⟩ := Set.mem_iUnion.mp hq
    exact Opens.mem_iSup.mpr ⟨⟨q, hq⟩, hyq⟩
  refine ⟨V, hKV, ?_⟩
  intro U hKU hUV
  have hcover : ∀ y : U, ∃ q : I, y.val ∈ (P q.val).domain := by
    intro y
    exact Opens.mem_iSup.mp (hUV y.property)
  choose idx hidx using hcover
  refine ⟨I, inferInstance, inferInstance, ⟨⟨fun q ↦ P q.val, ?_, idx, hidx⟩⟩⟩
  intro q
  apply hKU
  rw [hP]
  exact q.val.property

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem exists_factorCover_near_compact (hk : IsCompact K) (hne : K.Nonempty)
    (ht : ∀ x ∈ K, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ T x)
    (hz : ∀ x ∈ K, T x = 0) (hn : ∀ x ∈ K, ¬ T =ᶠ[𝓝 x] 0)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, s.val y = 0 → T y = 0) :
    ∃ V : Opens M, K ⊆ (V : Set M) ∧
      ∀ U : Opens M, K ⊆ (U : Set M) → U ≤ V →
        ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), Nonempty (FactorCover T s U I) := by
  apply exists_finite_factorCover hk hne
  intro x hx
  exact exists_factorPatch (ht x hx) (hz x hx) (hn x hx) (hs x hx)

end ComplexGeometry.LineCocycle
