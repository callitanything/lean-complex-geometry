module

import ComplexGeometry.Fibration.Residue.Sum.StructureLiftQuotient
public import ComplexGeometry.Fibration.Residue.Sum.PrincipalPartDifferential
public import ComplexGeometry.Fibration.Residue.PrincipalParts.Sequence
public import ComplexGeometry.Sheaf.StructureResolution.StructureLift

/-!
# Restriction of a prescribed ambient lift to a holomorphic curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality
open HolomorphicOpen

namespace StructureResolution

variable {X : Type} [TopologicalSpace X] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  {T : Opens X} {V : Opens T}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

open LineCocycle

variable {ι : Type*} {L : LineCocycle E T ι} {s : L.sections}
  {P : SheafOfModules.{0} (holomorphicStructureSheaf E T)}
  {b : L.moduleSheaf ⟶ P} {q : ∀ y, moduleStalk (quotient E X) y}
  {t : Sec P V}

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C]
  {k : C → T} (hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ k)

theorem IsLift.representsPrincipalParts
    (h : IsLift (principalPartsInclusion s) b t q) (hb : Epi b) (hV : ∀ z, k z ∈ V)
    (a : C → ℂ) (ha : ∀ z, s.val (k z) = 0 → ∀ {W : Opens T} (i : W ≤ V)
      (hz : k z ∈ W) (l : L.sectionsOn W), action b W l = rst P i t → l.val ⟨k z,hz⟩ = a z) :
    RepresentsPrincipalParts (inclusion E X) (projection E X) q (Subtype.val ∘ k)
      (L.pullbackSections hk s) a := by
  obtain ⟨m,hm⟩ := h.exists_quotient
  refine ⟨m ∘ k,fun z ↦ ?_⟩
  obtain ⟨W,i,hz,l,hl⟩ := epi_lifts _ hb V t _ (hV z)
  obtain ⟨w,hw,hw',r,hr,hr',he⟩ := (hm i l hl ⟨k z,hz⟩).comp (y := z) hk.contMDiffAt
  refine ⟨w,hw,hw',r,hr,fun hs ↦ (hr' hs).trans (ha z ?_ i hz l hl),he⟩
  exact ((L.pullback hk).coeff_eq_zero_iff _ ((L.pullback hk).mem_domain z)).mp hs

end StructureResolution

end ComplexGeometry
