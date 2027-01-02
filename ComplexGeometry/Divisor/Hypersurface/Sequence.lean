module

import ComplexGeometry.Divisor.Structure.DivisorKernel
import ComplexGeometry.Sheaf.ClosedImmersion.ClosedImmersionUnit
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Divisor.Structure.DivisorModule
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit

/-!
# Restriction to a smooth hypersurface as the cokernel of its equation
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

variable {κ : Type*} (K : LineCocycle E M κ) (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  {ι : Type*} {L : LineCocycle E M ι} {s : L.sections}

namespace IsDefiningSection

variable (hs : IsDefiningSection s (range i))

include hs

theorem contractSection_comp_pullbackUnit :
    (contractSection s K).moduleMap ≫ K.pullbackUnit hi = 0 := by
  ext U a
  change (L.homLine K).sectionsOn (unop U) at a
  change (K.pullbackUnit hi).val.app U ((contractSection s K).mapOn (unop U) a) = 0
  apply (K.pullbackUnit_eq_zero_iff hi _).mpr
  intro x hx
  rw [Hom.mapOn_apply,contractSection_apply,(hs.zero_iff x.val).mpr hx,zero_mul]

def restrictionSequence : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  ShortComplex.mk _ _ (hs.contractSection_comp_pullbackUnit K hi)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]

variable (e : E ≃ₗ[ℂ] F × ℂ) (he : Topology.IsClosedEmbedding i)
  (hd : ∀ b, Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b))

include he hd in
theorem shortExact_restrictionSequence :
    (hs.restrictionSequence K hi).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (mono_contractSection_of_dense K hs.dense_ne_zero)
    (K.epi_pullbackUnit hi he hd)
  apply (Oka.Transfer.exact_iff _).2
  intro U t ht x hx
  change (K.pullbackUnit hi).val.app (op U) t = 0 at ht
  obtain ⟨a,ha⟩ := (hs.mem_range_contractSection_iff t).mpr
    ((K.pullbackUnit_eq_zero_iff hi t).mp ht)
  refine ⟨U, le_rfl, hx, a, ?_⟩
  change (contractSection s K).mapOn U a = _
  simpa only [Oka.Transfer.rst_id] using ha

include he hd in
/-- The quotient module represents the direct image of the restricted line. -/
def divisorModuleIso :
    divisorModule s K ≅ (holomorphicPushforward hi).obj (K.pullback hi).moduleSheaf :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    (hs.shortExact_restrictionSequence K hi he hd).gIsCokernel

include he hd in
theorem divisorProjection_comp_divisorModuleIso_hom :
    divisorProjection s K ≫ (hs.divisorModuleIso K hi he hd).hom = K.pullbackUnit hi := by
  apply IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    (hs.shortExact_restrictionSequence K hi he hd).gIsCokernel WalkingParallelPair.one

end IsDefiningSection

end LineCocycle

end ComplexGeometry
