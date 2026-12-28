module

public import ComplexGeometry.Sheaf.Open.Restriction.ResolutionRestriction
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.Manifold.Chart.ChartFunctions
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# From a scalar Cousin problem to sections of a line in a common frame
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {U V P Q : Opens M}

/-- A holomorphic function on the intersection is the difference of
holomorphic functions on the two smaller opens. -/
def HasCousinSplitting (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (U V P Q : Opens M) : Prop :=
  ∀ f : M → ℂ, (∀ x ∈ U ⊓ V, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) →
    ∃ a b : M → ℂ, (∀ x ∈ P, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x) ∧
      (∀ x ∈ Q, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ b x) ∧ ∀ x ∈ P ⊓ Q, f x = a x - b x

theorem HasCousinSplitting.sections (h : HasCousinSplitting E U V P Q) (i : P ≤ U) (j : Q ≤ V)
    (s : HolomorphicFunction E (U ⊓ V : Opens M)) :
    ∃ (a : HolomorphicFunction E P) (b : HolomorphicFunction E Q),
      holomorphicRestrict (inf_le_inf i j) s =
        holomorphicRestrict (inf_le_left (b := Q)) a - holomorphicRestrict inf_le_right b := by
  obtain ⟨f,hf,hr⟩ := exists_local_representative s
  obtain ⟨a,b,ha,hb,he⟩ := h f hr
  refine ⟨⟨a ∘ Subtype.val,fun x ↦ contMDiffAt_subtype_iff.mpr (ha _ x.property)⟩,
    ⟨b ∘ Subtype.val,fun x ↦ contMDiffAt_subtype_iff.mpr (hb _ x.property)⟩,?_⟩
  ext x
  exact (hf (Opens.inclusion (inf_le_inf i j) x)).symm.trans (he x.val x.property)

set_option backward.isDefEq.respectTransparency false in
theorem LineCocycle.splitsOnSmallerPair {ι : Type*} (L : LineCocycle E M ι) {k : ι}
    (hu : U ≤ L.domain k) (hv : V ≤ L.domain k) (i : P ≤ U) (j : Q ≤ V)
    (h : HasCousinSplitting E U V P Q) : SplitsOnSmallerPair L.moduleSheaf i j := by
  intro s
  change L.sectionsOn (U ⊓ V) at s
  let hi : U ⊓ V ≤ L.domain k := inf_le_left.trans hu
  let hp := i.trans hu
  let hq := j.trans hv
  obtain ⟨a,b,he⟩ := h.sections i j (L.localCoeffEquiv hi s)
  let u := (L.localCoeffEquiv hp).symm a
  let v := (L.localCoeffEquiv hq).symm b
  refine ⟨u,v,?_⟩
  change L.restrictSections (inf_le_inf i j) s =
    L.restrictSections (inf_le_left (b := Q)) u - L.restrictSections inf_le_right v
  apply (L.localCoeffEquiv ((inf_le_inf i j).trans hi)).injective
  rw [map_sub,L.localCoeffEquiv_restrict _ hi,L.localCoeffEquiv_restrict _ hp,
    L.localCoeffEquiv_restrict _ hq]
  unfold u v
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,he]

end ComplexGeometry
