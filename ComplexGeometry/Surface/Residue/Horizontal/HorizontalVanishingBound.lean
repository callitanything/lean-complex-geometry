module

public import ComplexGeometry.Surface.Residue.Evaluation.FibrePointGeneration
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalCurve

/-!
# A point bound for every defining section of a horizontal curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

universe u

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p) (d : Module.finrank ℂ E = 2)

include hc hpr d in
theorem exists_point_bound_horizontal :
    ∃ n : ℕ, 0 < n ∧ ∀ {D : Set X}, IsSmoothHorizontalCurve E p D →
      (∀ C : ↥(analyticComponents E (p ⁻¹' {b})), ∃ f : Fin n → X,
        Injective f ∧ ∀ r, f r ∈ C.val ∧ f r ∈ D) →
      ∀ {ι : Type u} {L : LineCocycle E X ι} {s : L.sections}, IsDefiningSection s D →
        Subsingleton (moduleCohomology (divisorModule (fibreDivisorSection hp b) L) 1) := by
  have h : IsCompactDivisor (fibreDivisorSection hp b) :=
    ⟨hc,by rw [fibreDivisor_support]; exact hpr.isCompact_preimage isCompact_singleton⟩
  obtain ⟨n,hn,ht⟩ := IsCompactDivisor.exists_point_bound_cohomology_one.{0,u} h d
  refine ⟨n,hn,?_⟩
  intro D hD hm ι L s hs
  apply ht s
  · exact (hD.finite b).subset fun y hy ↦
      ⟨(hs.zero_iff y).mp hy.2,(fibreDivisorSection_zero_iff hp b y).mp hy.1⟩
  · intro C
    have hC : C.val ∈ analyticComponents E (p ⁻¹' {b}) := by
      rw [← fibreDivisor_support hp b]
      exact C.property
    obtain ⟨f,hi,hf⟩ := hm ⟨C.val,hC⟩
    exact ⟨f,hi,fun r ↦ ⟨(hf r).1,(hs.zero_iff _).mpr (hf r).2⟩⟩

end ComplexGeometry
