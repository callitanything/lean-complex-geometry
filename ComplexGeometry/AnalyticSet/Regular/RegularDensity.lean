module

public import ComplexGeometry.Fibration.RegularValue.ComplexSard
public import ComplexGeometry.Manifold.Open.ProperRestriction
public import ComplexGeometry.AnalyticSet.AnalyticRank
public import ComplexGeometry.Fibration.RegularValue.RegularValues
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Density of regular values in any pair of complex dimensions

The Sard argument works on arbitrary Lindelöf sets of critical points.
For a map proper merely on the critical locus we apply it above compact
neighborhoods of target points. No countability hypothesis is needed
on either manifold in this case.
-/

@[expose] public section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N] {f : M → N}
  (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f)

include hf in
theorem isMeagre_criticalValues_of_lindelof [LindelofSpace M] :
    IsMeagre (f '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)}) := by
  let := isLindelof_iff_lindelofSpace.mp (isAnalyticSubset_criticalPoints hf).isClosed.isLindelof
  exact isMeagre_image_of_critical_mfderiv hf (fun _ h ↦ h)

variable [T2Space N]

include hf in
theorem dense_regularValues_of_lindelof [LindelofSpace M] :
    Dense {y | ∀ x, f x = y → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)} := by
  let := FiniteDimensional.proper ℂ F
  let := ChartedSpace.locallyCompactSpace F N
  refine (dense_of_mem_residual (isMeagre_criticalValues_of_lindelof hf)).mono ?_
  intro y hy x hx
  exact of_not_not fun hn ↦ hy ⟨x,hn,hx⟩

include hf in
theorem closed_nowhereDense_criticalValues_of_properOn
    (hp : IsProperMap (fun x : {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)} ↦ f x.val)) :
    IsClosed (f '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)}) ∧
    IsNowhereDense (f '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)}) := by
  let := FiniteDimensional.proper ℂ F
  let := ChartedSpace.locallyCompactSpace F N
  let S := {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)}
  have hc : IsClosed (f '' S) := by
    rw [image_eq_range]
    exact hp.isClosedMap.isClosed_range
  refine ⟨hc,hc.isNowhereDense_iff.mpr (interior_eq_empty_iff_dense_compl.mpr ?_)⟩
  apply dense_iff_inter_open.mpr
  rintro W hW ⟨y,hy⟩
  obtain ⟨K,hK,hyK⟩ := exists_compact_mem_nhds y
  let T := S ∩ f ⁻¹' K
  let : LindelofSpace T := isLindelof_iff_lindelofSpace.mp
    (isSigmaCompact_inter_preimage hp hK.isSigmaCompact).isLindelof
  have hm : IsMeagre (f '' T) := isMeagre_image_of_critical_mfderiv hf (fun _ h ↦ h.1)
  have hd : Dense (f '' T)ᶜ := dense_of_mem_residual hm
  obtain ⟨z,⟨hz,hz'⟩,hn⟩ := hd.inter_open_nonempty _ (hW.inter (isOpen_interior (s := K)))
    ⟨y,hy,mem_interior_iff_mem_nhds.mpr hyK⟩
  refine ⟨z,hz,?_⟩
  rintro ⟨x,hx,rfl⟩
  exact hn ⟨x,⟨hx,show f x ∈ K from interior_subset hz'⟩,rfl⟩

/-- The regular values, also those outside the range. -/
def regularValueLocus (hp : IsProperMap f) : Opens N :=
  ⟨(f '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)})ᶜ,
    (hp.isClosedMap _ (isAnalyticSubset_criticalPoints hf).isClosed).isOpen_compl⟩

omit [T2Space N] in
theorem mem_regularValueLocus (hp : IsProperMap f) (y : N) :
    y ∈ regularValueLocus hf hp ↔
      ∀ x, f x = y → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x) := by
  exact ⟨fun h x hx ↦ of_not_not fun hn ↦ h ⟨x,hn,hx⟩,
    fun h ⟨x,hx,he⟩ ↦ hx (h x he)⟩

theorem dense_regularValueLocus (hp : IsProperMap f) :
    Dense (regularValueLocus hf hp : Set N) :=
  (isClosed_isNowhereDense_iff_compl.mp
    (closed_nowhereDense_criticalValues_of_properOn hf
      (hp.comp (isAnalyticSubset_criticalPoints hf).isClosed.isProperMap_subtypeVal))).2

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  (e : E ≃ₗ[ℂ] D × F)

omit [T2Space N] in
theorem regularValueLocus_eq_regularValueOpen (hp : IsProperMap f) :
    regularValueLocus hf hp = regularValueOpen e hf hp := by
  ext y
  exact mem_regularValueLocus hf hp y

theorem dense_regularValueOpen (hp : IsProperMap f) :
    Dense (regularValueOpen e hf hp : Set N) := by
  rw [← regularValueLocus_eq_regularValueOpen]
  exact dense_regularValueLocus hf hp

omit [T2Space N] in
include hf in
theorem isMeagre_range_of_finrank_lt [LindelofSpace M]
    (h : Module.finrank ℂ E < Module.finrank ℂ F) : IsMeagre (range f) := by
  let : LindelofSpace (univ : Set M) := isLindelof_iff_lindelofSpace.mp isLindelof_univ
  rw [← image_univ]
  exact isMeagre_image_of_critical_mfderiv hf fun x _ hs ↦
    h.not_ge (LinearMap.finrank_le_finrank_of_surjective
      (f := modelDifferential E F f x) hs)

include hf in
theorem finrank_le_of_surjective_proper [Nonempty N] (hp : IsProperMap f)
    (hs : Surjective f) : Module.finrank ℂ F ≤ Module.finrank ℂ E := by
  obtain ⟨y,hy⟩ := (dense_regularValueLocus hf hp).nonempty
  obtain ⟨x,hx⟩ := hs y
  exact LinearMap.finrank_le_finrank_of_surjective (f := modelDifferential E F f x)
    ((mem_regularValueLocus hf hp y).mp hy x hx)

end ComplexGeometry
