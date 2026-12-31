module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic

/-!
# Local sheets of a compact unramified cover

A local diffeomorphism from a nonempty compact manifold onto a connected
manifold has a constant positive number of sheets. Local enumerations by
smooth inverse branches allow symmetric constructions even for nonnormal
covers. We use no global choice of compatible labels.
-/

public section

open Function Set
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {𝕜 E M N : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace E N] [T2Space M] [T2Space N] [CompactSpace M]
  [Nonempty M] [PreconnectedSpace N] {φ : M → N}

omit [T2Space M] in
theorem surjective_of_compact_localDiffeomorph
    (hφ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ φ) : Surjective φ := by
  have hc : IsClosed (range φ) := (isCompact_range hφ.contMDiff.continuous).isClosed
  have ho : IsOpen (range φ) := hφ.isOpen_range
  have hn : (range φ).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    exact ⟨φ x, x, rfl⟩
  have h : range φ = univ := (show IsClopen (range φ) from ⟨hc, ho⟩).eq_univ hn
  exact range_eq_univ.mp h

/-- All fibers have a common finite index set, locally realized by
simultaneously defined inverse branches. -/
theorem exists_finite_local_sheets
    (hφ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ φ) :
    ∃ d : ℕ, 0 < d ∧ ∀ y : N, ∃ (U : Set N) (σ : Fin d → N → M),
      IsOpen U ∧ y ∈ U ∧
      (∀ i, IsLocalDiffeomorphOn 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (σ i) U) ∧
      ∀ z ∈ U, ∃ e : Fin d ≃ {x : M // φ x = z}, ∀ i, (e i).val = σ i z := by
  classical
  let fiber (y : N) := φ ⁻¹' {y}
  have hs : Surjective φ := surjective_of_compact_localDiffeomorph hφ
  have hc : IsCoveringMap φ := isLocalHomeomorph_iff_isCoveringMap.mp hφ.isLocalHomeomorph
  have hlocal (y : N) : ∃ U : Set N, IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, Nonempty (fiber y ≃ fiber z) := by
    obtain ⟨x, rfl⟩ := hs y
    let : Nonempty (fiber (φ x)) := ⟨⟨x, rfl⟩⟩
    let e := (hc (φ x)).toTrivialization
    have hy : φ x ∈ e.baseSet := (hc (φ x)).mem_toTrivialization_baseSet
    refine ⟨e.baseSet, e.open_baseSet, hy, ?_⟩
    intro z hz
    exact ⟨(e.preimageSingletonHomeomorph hy).toEquiv.trans
      (e.preimageSingletonHomeomorph hz).toEquiv.symm⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let y₀ := φ x₀
  let Z : Set N := {y | Nonempty (fiber y₀ ≃ fiber y)}
  have hZo : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U, hU, hyU, hUeq⟩ := hlocal y
    apply Filter.mem_of_superset (hU.mem_nhds hyU)
    intro z hz
    exact ⟨hy.some.trans (hUeq z hz).some⟩
  have hZc : IsClosed Z := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U, hU, hyU, hUeq⟩ := hlocal y
    apply Filter.mem_of_superset (hU.mem_nhds hyU)
    intro z hz hzZ
    exact hy ⟨hzZ.some.trans (hUeq z hz).some.symm⟩
  have hZ : Z = univ := (show IsClopen Z from ⟨hZc, hZo⟩).eq_univ
    ⟨y₀, ⟨Equiv.refl _⟩⟩
  have hsame (y : N) : Nonempty (fiber y₀ ≃ fiber y) := by
    have : y ∈ Z := hZ ▸ mem_univ y
    exact this
  have hcompact : IsCompact (fiber y₀) :=
    (isClosed_singleton.preimage hφ.contMDiff.continuous).isCompact
  have hdisc : IsDiscrete (fiber y₀) := ⟨(hc y₀).1⟩
  let : Finite (fiber y₀) := (hcompact.finite hdisc).to_subtype
  let : Fintype (fiber y₀) := Fintype.ofFinite _
  let d := Fintype.card (fiber y₀)
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨⟨x₀, rfl⟩⟩
  refine ⟨d, hd, ?_⟩
  intro y
  let : Nonempty (fiber y) := by
    obtain ⟨x, hx⟩ := hs y
    exact ⟨⟨x, hx⟩⟩
  let a : Fin d ≃ fiber y := (Fintype.equivFin (fiber y₀)).symm.trans (hsame y).some
  let e := (hc y).toTrivialization
  have hy : y ∈ e.baseSet := (hc y).mem_toTrivialization_baseSet
  let branch (i : Fin d) (z : N) : M := e.toOpenPartialHomeomorph.symm (z, a i)
  let b (i : Fin d) : M := branch i y
  let σ (i : Fin d) : N → M := (hφ (b i)).localInverse
  have hb (i : Fin d) : φ (b i) = y := e.proj_symm_apply' hy
  have hnear (i : Fin d) : ∀ᶠ z in 𝓝 y,
      z ∈ (hφ (b i)).localInverse.source ∧
      branch i z ∈ (hφ (b i)).localInverse.target ∧ z ∈ e.baseSet := by
    have hs' : (hφ (b i)).localInverse.source ∈ 𝓝 y := by
      rw [← hb i]
      exact (hφ (b i)).localInverse_open_source.mem_nhds
        (hφ (b i)).localInverse_mem_source
    have ht : (hφ (b i)).localInverse.target ∈ 𝓝 (b i) :=
      (hφ (b i)).localInverse.open_target.mem_nhds
        (hφ (b i)).localInverse_mem_target
    have hbt : Filter.Tendsto (branch i) (𝓝 y) (𝓝 (b i)) :=
      (e.continuousAt_symm_prodMk_left hy).tendsto
    filter_upwards [hs', hbt ht, e.open_baseSet.mem_nhds hy] with z hz₁ hz₂ hz₃
    exact ⟨hz₁, hz₂, hz₃⟩
  have hall : ∀ᶠ z in 𝓝 y, ∀ i, z ∈ (hφ (b i)).localInverse.source ∧
      branch i z ∈ (hφ (b i)).localInverse.target ∧ z ∈ e.baseSet :=
    Filter.eventually_all.mpr hnear
  obtain ⟨U, hUsub, hUopen, hyU⟩ := mem_nhds_iff.mp hall
  refine ⟨U, σ, hUopen, hyU, ?_, ?_⟩
  · intro i z
    exact (hφ (b i)).localInverse.isLocalDiffeomorphAt _ _ _ (hUsub z.2 i).1
  · intro z hz
    have hbr (i : Fin d) : branch i z = σ i z := by
      have hi := hUsub hz i
      have hproj : φ (branch i z) = z := e.proj_symm_apply' hi.2.2
      have hleft := (hφ (b i)).localInverse_left_inv hi.2.1
      simpa [hproj, σ] using hleft.symm
    have hzbase : z ∈ e.baseSet := (hUsub hz (⟨0, hd⟩ : Fin d)).2.2
    let q : Fin d ≃ fiber z := a.trans (e.preimageSingletonHomeomorph hzbase).toEquiv.symm
    refine ⟨q, ?_⟩
    intro i
    change ((e.preimageSingletonHomeomorph hzbase).symm (a i)).val = σ i z
    simpa only [Bundle.Trivialization.preimageSingletonHomeomorph_symm_apply] using hbr i

/-- Compactness supplies finiteness for all sheets of the covering. -/
theorem finiteCovering_of_compact_localDiffeomorph
    (hφ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ φ) :
    IsCoveringMap φ ∧ ∀ y, Finite {x // φ x = y} := by
  obtain ⟨d, _, hloc⟩ := exists_finite_local_sheets hφ
  refine ⟨isLocalHomeomorph_iff_isCoveringMap.mp hφ.isLocalHomeomorph, fun y ↦ ?_⟩
  obtain ⟨_, _, _, hy, _, he⟩ := hloc y
  obtain ⟨e, _⟩ := he y hy
  exact Finite.of_equiv (Fin d) e

end ComplexGeometry
