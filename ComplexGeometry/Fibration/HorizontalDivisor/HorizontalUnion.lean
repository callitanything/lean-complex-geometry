module

import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalFamily
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalCurve
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTubeDisc

/-!
# A common base open for finitely many boxes
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

namespace HorizontalBox

open scoped Function

variable {ι : Type} [Finite ι] {a : ι → X} (H : ∀ i, HorizontalBox E p b (a i))
  (hd : Pairwise (Disjoint on fun i ↦ (H i).patch))

variable [T2Space X] [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (U : Opens B) (hb : b ∈ U)

include e hd hb in
theorem exists_curve_of_disjoint (hU : ∀ i, U ≤ (H i).baseOpen hp.continuous) (n : ℕ) :
    ∃ D : Set (fiberTube hp.continuous U), IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D ∧
      D ⊆ Subtype.val ⁻¹' (⋃ i, (H i).patch) ∧
      ∀ i, (H i).discOn hp.continuous U ((H i).chart (a i)).1 ⊆ D ∧
        ∃ f : Fin n → fiberTube hp.continuous U, Injective f ∧
          ∀ r, p (f r).val = b ∧ (f r).val ∈ (H i).patch ∧ f r ∈ D := by
  choose A hA hsub hcen hf using fun i ↦ (H i).exists_curve hp e U hb (hU i) n
  refine ⟨⋃ i, A i, IsSmoothHorizontalCurve.iUnion_of_disjoint hA
    (fun i j h ↦ ((hd h).preimage _).mono (hsub i) (hsub j)),iUnion_subset fun i ↦
    (hsub i).trans (preimage_mono (subset_iUnion (fun j ↦ (H j).patch) i)),fun i ↦
    ⟨(hcen i).trans (subset_iUnion A i),?_⟩⟩
  obtain ⟨f,hi,hm⟩ := hf i
  exact ⟨f,hi,fun r ↦ ⟨(hm r).1,hsub i (hm r).2,mem_iUnion.mpr ⟨i,(hm r).2⟩⟩⟩

omit [T2Space X] [IsManifold 𝓘(ℂ) ∞ B] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] in
theorem exists_baseOpen (hp' : Continuous p) :
    ∃ V : Opens B, b ∈ V ∧ ∀ i, V ≤ (H i).baseOpen hp' := by
  have h : ∀ᶠ y in 𝓝 b, ∀ i, y ∈ (H i).baseOpen hp' := eventually_all.mpr fun i ↦
    ((H i).baseOpen hp').isOpen.eventually_mem ((H i).mem_baseOpen hp')
  obtain ⟨W,hs,ho,hb'⟩ := mem_nhds_iff.mp h
  exact ⟨⟨W,ho⟩,hb',fun i _ hy ↦ hs hy i⟩

end HorizontalBox

end ComplexGeometry
