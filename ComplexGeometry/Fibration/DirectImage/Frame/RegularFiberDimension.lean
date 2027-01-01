module

public import ComplexGeometry.Fibration.Section.FiberDimension
import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
import ComplexGeometry.Manifold.Submersion.Kernel
import ComplexGeometry.LineBundle.Bundle

/-!
# Dimension of the section space of one regular fiber

Only the differential on the chosen fiber enters the definition.
The same family may have singular fibers elsewhere.
-/

public noncomputable section

open Filter Function Module Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace EmbeddedAtlas

variable {F G E M ι : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {S : Set M}

/-- Sections of a line cocycle on an embedded submanifold, in the frames pulled back from
 the ambient manifold. -/
@[expose] noncomputable def restrictedSections (A : EmbeddedAtlas F E S)
    (L : LineCocycle E M ι) : Submodule ℂ (S → ℂ) := by
  letI := A.chartedSpace
  letI := A.isManifold
  exact (L.pullback A.contMDiff_val).sections

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The section submodule is independent of the embedded atlas, even when the model spaces
have different types. -/
theorem restrictedSections_eq (A : EmbeddedAtlas F E S) (C : EmbeddedAtlas G E S)
    (L : LineCocycle E M ι) : A.restrictedSections L = C.restrictedSections L := by
  let := A.chartedSpace
  let := A.isManifold
  let := C.chartedSpace
  let := C.isManifold
  apply le_antisymm
  · intro s hs
    have h : ContMDiff 𝓘(ℂ,G) 𝓘(ℂ,F) ∞ (C.equiv A) := (C.equiv A).contMDiff
    have ht := (L.pullback A.contMDiff_val).pullback_mem h hs
    simpa only [restrictedSections, LineCocycle.pullback_comp, Function.comp_def, equiv_apply] using ht
  · intro s hs
    have h : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,G) ∞ (A.equiv C) := (A.equiv C).contMDiff
    have ht := (L.pullback C.contMDiff_val).pullback_mem h hs
    simpa only [restrictedSections, LineCocycle.pullback_comp, Function.comp_def, equiv_apply] using ht

end EmbeddedAtlas

section RegularFiberSections

variable {E D ι M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)

/-- Sections on a regular fiber in the pulled-back frames. The submodule is bottom when
 the fiber is empty. -/
noncomputable def regularFiberSections (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    Submodule ℂ (↥(p ⁻¹' {b}) → ℂ) := by
  classical
  by_cases h : Nonempty ↥(p ⁻¹' {b})
  · let x := Classical.choice h
    let d : E →L[ℂ] D := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x
    have hsur : Surjective d := hd x x.property
    let : FiniteDimensional ℂ D := FiniteDimensional.of_surjective d.toLinearMap hsur
    let e := Classical.choice (nonempty_linearEquiv_ker_prod d hsur)
    exact (regularFiberAtlas e hp b hd).restrictedSections L
  · exact ⊥

/-- The regular-fiber sections agree with those from any embedded atlas on the fiber. -/
theorem regularFiberSections_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    (A : EmbeddedAtlas F E (p ⁻¹' {b})) :
    regularFiberSections hp L b hd = A.restrictedSections L := by
  classical
  unfold regularFiberSections
  split
  · apply EmbeddedAtlas.restrictedSections_eq
  · rename_i h
    have : IsEmpty ↥(p ⁻¹' {b}) := not_nonempty_iff.mp h
    symm
    apply le_antisymm ?_ bot_le
    intro s hs
    change s = 0
    funext x
    exact isEmptyElim x

/-- An empty regular fiber has the zero section submodule. -/
theorem regularFiberSections_eq_bot_of_isEmpty (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    (h : ∀ x, p x ≠ b) : regularFiberSections hp L b hd = ⊥ := by
  classical
  unfold regularFiberSections
  split
  · rename_i hn
    obtain ⟨x⟩ := hn
    exact (h x x.property).elim
  · rfl

/-- The dimension of sections on one regular fiber. For an infinite-dimensional section space,
`Module.finrank` is zero. -/
@[expose] noncomputable def regularFiberSectionDimension (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) : ℕ :=
  Module.finrank ℂ (regularFiberSections hp L b hd)

/-- The dimension is the finrank of the section submodule on the regular fiber. -/
theorem regularFiberSectionDimension_eq_finrank (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    regularFiberSectionDimension hp L b hd = Module.finrank ℂ (regularFiberSections hp L b hd) := rfl

/-- The dimension of sections is zero when the regular fiber is empty. -/
theorem regularFiberSectionDimension_eq_zero_of_isEmpty (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    (h : ∀ x, p x ≠ b) : regularFiberSectionDimension hp L b hd = 0 := by
  rw [regularFiberSectionDimension_eq_finrank, regularFiberSections_eq_bot_of_isEmpty hp L b hd h]
  exact finrank_zero_of_subsingleton

/-- The sections on a compact Hausdorff regular fiber form a finite-dimensional space. -/
theorem regularFiberSections_finiteDimensional (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    [T2Space ↥(p ⁻¹' {b})] (hc : IsCompact (p ⁻¹' {b})) :
    FiniteDimensional ℂ (regularFiberSections hp L b hd) := by
  classical
  by_cases hn : Nonempty ↥(p ⁻¹' {b})
  · let x := Classical.choice hn
    let d : E →L[ℂ] D := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x
    have hs : Surjective d := hd x x.property
    let : FiniteDimensional ℂ D := FiniteDimensional.of_surjective d.toLinearMap hs
    obtain ⟨e⟩ := nonempty_linearEquiv_ker_prod d hs
    let A := regularFiberAtlas e hp b hd
    let := A.chartedSpace
    let := A.isManifold
    let : CompactSpace ↥(p ⁻¹' {b}) := isCompact_iff_compactSpace.mp hc
    rw [regularFiberSections_eq hp L b hd A]
    exact (L.pullback A.contMDiff_val).finiteDimensional_sections
  · have hempty : ∀ x, p x ≠ b := fun x hx ↦ hn ⟨⟨x, hx⟩⟩
    rw [regularFiberSections_eq_bot_of_isEmpty hp L b hd hempty]
    infer_instance

/-- On a compact Hausdorff regular fiber, positive section dimension is equivalent to the
existence of a nonzero section in the pulled-back frames. -/
theorem regularFiberSectionDimension_pos_iff (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))
    [T2Space ↥(p ⁻¹' {b})] (hc : IsCompact (p ⁻¹' {b})) :
    1 ≤ regularFiberSectionDimension hp L b hd ↔
      ∃ s : regularFiberSections hp L b hd, s ≠ 0 := by
  let := regularFiberSections_finiteDimensional hp L b hd hc
  rw [regularFiberSectionDimension_eq_finrank]
  exact Module.finrank_pos_iff_exists_ne_zero

end RegularFiberSections

variable {E F D ι M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × D)
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)

theorem regularFiberSectionDimension_eq (L : LineCocycle E M ι) (b : B)
    (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    regularFiberSectionDimension hp L b (fun x _ ↦ hd x) = fiberSectionDimension e hp hd L b := by
  rw [regularFiberSectionDimension_eq_finrank, regularFiberSections_eq hp _ _ _ (regularFiberAtlas e hp _ _)]
  rfl

theorem regularFiberSectionDimension_canonical (m : ℤ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    regularFiberSectionDimension hp ((canonicalLine E M).power m) b hd =
      (let A := regularFiberAtlas e hp b hd
       letI := A.chartedSpace
       letI := A.isManifold
       Module.finrank ℂ (canonicalPower F ↥(p ⁻¹' {b}) m)) := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  rw [regularFiberSectionDimension_eq_finrank, regularFiberSections_eq hp _ _ _ (regularFiberAtlas e hp _ _)]
  exact ((regularFiberAdjunction e hp b hd).power m).finrank_eq

end ComplexGeometry
