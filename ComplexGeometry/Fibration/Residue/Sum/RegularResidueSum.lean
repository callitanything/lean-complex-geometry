module

import ComplexGeometry.Fibration.Residue.Sum.HorizontalResidueSum
public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Fibration.Residue.Trace.ResidueAdjunction

/-!
# The horizontal residue identity on an actual compact regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable [T2Space M]

include hp in
theorem sum_residues_regularFiber (η : (canonicalLine E M).sections)
    (v : (L.pullback hj).sections) (b : B) (hk : IsCompact (p ⁻¹' {b}))
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (T : Finset D) (hT : ∀ y, y ∈ T ↔ p (j y) = b) (hjj : InjOn j T)
    (hout : ∀ x, p x = b → s.val x = 0 → x ∈ range j)
    (ht : ∀ y ∈ T, modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0)
    (hlift : let A := regularFiberAtlas e hp b hd
             letI := A.chartedSpace
             letI := A.isManifold
             ∃ u : (L.pullback A.contMDiff_val).sections,
               ∀ x y, x.val = j y → u.val x = v.val y) :
    ∑ y ∈ T, (residueForm e s hj hz hdj hds η v).val y /
      modelDifferential ℂ ℂ (p ∘ j) y 1 = 0 := by
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  let := isCompact_iff_compactSpace.mp hk
  apply sum_horizontal_residues e hp A.contMDiff_val (b := b) (fun x ↦ x.property)
    A.injective_mfderiv_val (fun x ↦ hd x.val x.property) s hj hz hdj hds η v T
    Subtype.val_injective hjj _ _ ht hlift
  · exact fun y hy ↦ ⟨⟨j y,(hT y).mp hy⟩, rfl⟩
  · intro x hx
    obtain ⟨y,hy⟩ := hout x.val x.property hx
    exact ⟨y, (hT y).mpr (by rw [hy]; exact x.property), hy.symm⟩

include hp in
theorem sum_residues_of_lift (η : (canonicalLine E M).sections)
    (v : (L.pullback hj).sections) (b : B) (hk : IsCompact (p ⁻¹' {b}))
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (T : Finset D) (hT : ∀ y, y ∈ T ↔ p (j y) = b) (hjj : InjOn j T)
    (hout : ∀ x, p x = b → s.val x = 0 → x ∈ range j)
    (ht : ∀ y ∈ T, modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0)
    (hlift : ∃ u : L.sections, ∀ y ∈ T, u.val (j y) = v.val y) :
    ∑ y ∈ T, (residueForm e s hj hz hdj hds η v).val y /
      modelDifferential ℂ ℂ (p ∘ j) y 1 = 0 := by
  obtain ⟨u,hu⟩ := hlift
  apply sum_residues_regularFiber e hp s hj hz hdj hds η v b hk hd T hT hjj hout ht
  let A := regularFiberAtlas e hp b hd
  let := A.chartedSpace
  let := A.isManifold
  refine ⟨L.pullbackSections A.contMDiff_val u, fun x y he ↦ ?_⟩
  change u.val x.val = v.val y
  rw [he, hu _ ((hT y).mpr (by rw [← he]; exact x.property))]

end LineCocycle

end ComplexGeometry
