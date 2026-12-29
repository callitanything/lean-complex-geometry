module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index

/-!
# Homogeneous scalar symbols and index zero
-/

@[expose] public noncomputable section

open Bundle TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions
namespace ComplexGeometry.SurfaceAnalysis

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ} {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {a : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℂ}
  [Nontrivial V]

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

/-- Read the scalar symbol from one diagonal entry in each local trivialization. -/
theorem homogeneous_of_smul
    (hs : ∀ x ξ, sectionClassicalPrincipalSymbol m P x ξ = a x ξ • LinearMap.id) :
    a ∈ homogeneousCotangentSymbols n M m := by
  classical
  obtain ⟨N,c,ψ,ρ,hψ,hρ,hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  let w := fun i ↦ (chartAt (CoordinateSpace n) (c i)).cutoffPullback
    (IsManifold.chart_mem_maximalAtlas (c i)) (ψ i) 1
  let t := fun i ↦ trivializationAt V E (c i)
  have hlocal (i : Fin N) (x : M) (hx : x ∈ tsupport (w i)) : ρ i x = 1 := by
    change x ∈ tsupport ((chartAt (CoordinateSpace n) (c i)).cutoffPullback
      (IsManifold.chart_mem_maximalAtlas (c i)) (ψ i) 1) at hx
    rw [tsupport_cutoffPullback_one] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact hρψ i y hy
  have hw (i : Fin N) : tsupport (w i) ⊆ (t i).baseSet := by
    intro x hx
    apply hρ i
    apply subset_tsupport
    exact show ρ i x ≠ 0 by rw [hlocal i x hx]; exact one_ne_zero
  let b := Module.finBasis ℂ V
  let k : Fin (Module.finrank ℂ V) := ⟨0,Module.finrank_pos⟩
  let v := b k
  let ℓ := (b.coord k).toContinuousLinearMap
  have hv : ℓ v = 1 := by simp [ℓ,v]
  let parts := fun i x ξ ↦ (w i x : ℂ) * a x ξ
  have hp (i : Fin N) : parts i ∈ homogeneousCotangentSymbols n M m := by
    have h := mem_sectionHomogeneousCotangentSymbols_iff.mp
      (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := P) (m := m))
      (t i) (w i) (hw i) v (t i) (ρ i) (hρ i) ℓ
    convert h using 1
    funext x ξ
    by_cases hx : w i x = 0
    · simp [parts,hx]
    have hxt : x ∈ (t i).baseSet := hw i (subset_tsupport _ hx)
    rw [hs,LinearMap.smul_apply,LinearMap.id_apply, map_smul, map_smul,
      ← (t i).symmL_apply (R := ℂ) hxt, (t i).continuousLinearMapAt_symmL hxt,
      hv,hlocal i x (subset_tsupport _ hx)]
    simp [parts]
  have he : a = ∑ i, parts i := by
    funext x ξ
    simp only [Finset.sum_apply,parts,← Finset.sum_mul,← Complex.ofReal_sum]
    change a x ξ = ((∑ i, w i x : ℝ) : ℂ) * a x ξ
    rw [show (∑ i, w i x) = 1 from hψ x, Complex.ofReal_one, one_mul]
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ hp i

/-- Pass the zero index of the Sobolev realization to the map on smooth sections. -/
theorem smooth_index_zero_of_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hs : ∀ x ξ, sectionClassicalPrincipalSymbol m P x ξ = a x ξ • LinearMap.id)
    (ha : ∀ x ξ, ξ ≠ 0 → a x ξ ∈ Complex.slitPlane) : P.index = 0 := by
  obtain ⟨N,c,ψ,ρ,hψ,hρ,hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  have he := isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id hs
    fun x ξ hξ ↦ Complex.slitPlane_ne_zero (ha x ξ hξ)
  rw [← he.index_sectionChartSobolevExtension_eq_index
    (t := fun i ↦ trivializationAt V E (c i)) (hρ := hρ) (b := Module.finBasis ℂ V)
    (t' := fun j ↦ trivializationAt V E (c j)) (hχ := hρ) (b' := Module.finBasis ℂ V)
    hP hψ hρψ hψ hρψ 0]
  exact index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id
    hP (homogeneous_of_smul hs) ha hs hψ hρψ hψ hρψ 0

end ComplexGeometry.SurfaceAnalysis
