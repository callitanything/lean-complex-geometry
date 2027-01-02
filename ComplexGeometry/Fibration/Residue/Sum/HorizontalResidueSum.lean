module

import ComplexGeometry.Curve.Residue.SectionResidueSum
import ComplexGeometry.Fibration.Residue.Trace.ResidueSwap
public import ComplexGeometry.Fibration.Residue.Trace.ResidueAdjunction

/-!
# The obstruction to lifting a numerator from the horizontal divisor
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
variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {i : C → M} {b : B} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (hc : ∀ x, p (i x) = b)
  (hdi : ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i x))
  (hdp : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i x)))
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable [CompactSpace C] [T2Space C]

include hp hc hdi hdp in
/-- The numerator needs a lift on this one fiber only. The finite set
`T` parametrizes its intersections with the horizontal divisor. -/
theorem sum_horizontal_residues (η : (canonicalLine E M).sections)
    (v : (L.pullback hj).sections) (T : Finset D) (hii : Injective i) (hjj : InjOn j T)
    (hin : ∀ y ∈ T, ∃ x, i x = j y)
    (hout : ∀ x, s.val (i x) = 0 → ∃ y ∈ T, i x = j y)
    (ht : ∀ y ∈ T, modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0)
    (hlift : ∃ u : (L.pullback hi).sections, ∀ x y, i x = j y → u.val x = v.val y) :
    ∑ y ∈ T, (residueForm e s hj hz hdj hds η v).val y /
      modelDifferential ℂ ℂ (p ∘ j) y 1 = 0 := by
  classical
  obtain ⟨u,hu⟩ := hlift
  choose f hf using fun y : T ↦ hin y y.property
  have hf' : Injective f := by
    intro y y' he
    apply Subtype.ext
    exact hjj y.property y'.property ((hf y).symm.trans ((congrArg i he).trans (hf y')))
  let k : T ↪ C := ⟨f,hf'⟩
  let S := T.attach.map k
  have hS (x : C) : x ∈ S ↔ (L.pullbackSections hi s).val x = 0 := by
    rw [pullbackSections_apply, Finset.mem_map]
    constructor
    · rintro ⟨y, _, rfl⟩
      change s.val (i (f y)) = 0
      rw [hf, hz]
    · intro hx
      obtain ⟨y,hy,he⟩ := hout x hx
      exact ⟨⟨y,hy⟩, Finset.mem_attach _ _, hii ((hf _).trans he.symm)⟩
  have hd (x : C) (hx : x ∈ S) : sectionDifferential (L.pullbackSections hi s) x 1 ≠ 0 := by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact (fiberJacobian_div_sectionDifferential e hp hi hc hdi hdp s hj hz hdj hds
      (hf y) (ht y y.property)).1
  rw [← sum_section_residues (fiberOneForm e hp hi hc hdi hdp η) u (L.pullbackSections hi s)
    S hS hd, Finset.sum_map, ← T.sum_attach]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hu (k y) y (hf y)]
  exact (fiber_residue_eq_horizontal e hp hi hc hdi hdp s hj hz hdj hds η v
    (hf y) (ht y y.property)).symm

end LineCocycle

end ComplexGeometry
