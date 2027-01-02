module

public import ComplexGeometry.Fibration.Residue.Trace.Pairing
import ComplexGeometry.Fibration.RegularValue.CodiscreteRegular
public import ComplexGeometry.Fibration.RegularFiber.Basic
import ComplexGeometry.Fibration.Connected.CodiscreteFibers
import ComplexGeometry.Fibration.Residue.Sum.RegularResidueSum
import ComplexGeometry.LineBundle.Section.Identity

/-!
# The trace kills lifted principal parts even over the exceptional values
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

variable [T2Space M] [T2Space D] (hcl : IsClosedMap (p ∘ j)) (hf : ∀ t, ((p ∘ j) ⁻¹' {t}).Finite)
variable (hpr : IsProperMap p) (hjj : Injective j) (hs : ∀ x, s.val x = 0 → x ∈ range j)
  (η : (canonicalLine E M).sections)

include hpr hjj hs

/-- It suffices to lift the numerator separately over each
regular fiber outside a closed discrete set. -/
theorem residueTrace_eq_zero_of_regular_lifts (v : (L.pullback hj).sections)
    (hlift : ∀ᶠ t in Filter.codiscrete B,
      ∀ hd : ∀ x, p x = t → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x),
      let A := regularFiberAtlas e hp t hd
      letI := A.chartedSpace
      letI := A.isManifold
      ∃ u : (L.pullback A.contMDiff_val).sections,
        ∀ x y, x.val = j y → u.val x = v.val y) :
    residueTrace e hp s hj hz hdj hds hcl hf η v = 0 := by
  have hq : ∀ᶠ t in Filter.codiscrete B, ∀ y, (p ∘ j) y = t →
      modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0 :=
    mem_codiscrete_iff_forall_mem_nhdsNE.mpr
      (eventually_regular_of_finite_curve_map (hp.comp hj) hcl hf)
  apply eq_of_dense (dense_of_mem_codiscrete_curve
    ((eventually_regularValue_curve hp hpr.isClosedMap).and (hq.and hlift)))
  rintro t ⟨hd,ht,hu⟩
  let T := (hf t).toFinset
  have hT : ∀ y, y ∈ T ↔ (p ∘ j) y = t := fun y ↦ (hf t).mem_toFinset
  rw [residueTrace_apply, differentialTrace_apply _ _ _ _ ht T hT]
  exact sum_residues_regularFiber e hp s hj hz hdj hds η v t
    (hpr.isCompact_preimage isCompact_singleton) hd T hT hjj.injOn (fun x _ ↦ hs x)
    (fun y hy ↦ ht y ((hT y).mp hy)) (hu hd)

theorem residueTrace_pullback (u : L.sections) :
    residueTrace e hp s hj hz hdj hds hcl hf η (L.pullbackSections hj u) = 0 := by
  apply residueTrace_eq_zero_of_regular_lifts e hp s hj hz hdj hds hcl hf hpr hjj hs η
  filter_upwards with t hd
  let A := regularFiberAtlas e hp t hd
  let := A.chartedSpace
  let := A.isManifold
  refine ⟨L.pullbackSections A.contMDiff_val u, fun x y hxy ↦ ?_⟩
  exact congrArg u.val hxy

theorem residueTrace_eq_of_sub_lift {v w : (L.pullback hj).sections}
    (h : ∃ u : L.sections, v - w = L.pullbackSections hj u) :
    residueTrace e hp s hj hz hdj hds hcl hf η v =
      residueTrace e hp s hj hz hdj hds hcl hf η w := by
  obtain ⟨u,hu⟩ := h
  rw [← sub_eq_zero, ← map_sub, hu, residueTrace_pullback e hp s hj hz hdj hds hcl hf hpr hjj hs]

end LineCocycle

end ComplexGeometry
