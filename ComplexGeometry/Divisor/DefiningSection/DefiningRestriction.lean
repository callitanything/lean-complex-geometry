module

public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Manifold.Open.OpenRestriction
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# A transverse defining section restricts to each open
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  {K : LineCocycle E M κ} {s : L.sections} {S : Set M}

theorem IsDefiningSection.toOpen (hs : IsDefiningSection s S) (U : Opens M) :
    IsDefiningSection (L.toOpen U s) (Subtype.val ⁻¹' S) := by
  refine ⟨fun x ↦ hs.zero_iff x.val, ?_⟩
  intro x hx
  let f := L.coeff s.val (L.indexAt x.val)
  have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x.val :=
    L.mem_sections_iff_at_index.mp s.property x.val
  have hv := isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) U x
  let e := hv.mfderivToContinuousLinearEquiv (by simp)
  change Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (f ∘ (Subtype.val : U → M)) x)
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp))
    (hv.contMDiffAt.mdifferentiableAt (by simp))]
  exact (hs.transverse x.val hx).comp e.surjective

end LineCocycle

end ComplexGeometry
