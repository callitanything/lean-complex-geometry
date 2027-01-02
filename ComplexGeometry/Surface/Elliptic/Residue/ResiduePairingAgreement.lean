module

import ComplexGeometry.Surface.Elliptic.Residue.PairingFiberResidue
import ComplexGeometry.LineBundle.Section.PuncturedAgreement
import ComplexGeometry.Sheaf.StructureResolution.StructureFrameLift
public import ComplexGeometry.Surface.Elliptic.Residue.LocalResiduePairing
import ComplexGeometry.Fibration.Connected.CodiscreteFibers

/-!
# Agreement of local residue pairings over all base values
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Oka.Grauert.Locality Oka.Stein.Open
open LineCocycle HolomorphicOpen

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} {hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p}
  {hpr : IsProperMap p} {e : E ≃ₗ[ℂ] ℂ × ℂ}
  {ι κ : Type*} {A : LineCocycle ℂ B ι} {R : LineCocycle ℂ B κ}
  {φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf}
  {ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp}

open Oka.Transfer

namespace LocalResiduePairing

variable (a : LocalResiduePairing hp hpr e φ ρ)

open StructureResolution

/-- Two local maps agree everywhere on the intersection of their domains.
Only the nearby fibers used for the comparison have to be regular. -/
theorem agree (a' : LocalResiduePairing hp hpr e φ ρ) {b : B}
    (hb : b ∈ up a.U a.W) (hb' : b ∈ up a'.U a'.W) :
    a.u.val ⟨b,hb⟩ = a'.u.val ⟨b,hb'⟩ := by
  let := nhdsNE_neBot_curve b
  obtain ⟨T,ht,r,hr,w,hw⟩ := exists_frame_lift hp ρ b
  apply sectionsOn_eq_of_eventually_nhdsNE a.u a'.u hb hb'
  filter_upwards [a.eventually_hasFiberResidue hb ht r w hw,
    a'.eventually_hasFiberResidue hb' ht r w hw] with y hy hy'
  obtain ⟨hu,hv,hd,hs⟩ := hy
  obtain ⟨hu',hv',hd',hs'⟩ := hy'
  refine ⟨hu,hu',mul_right_cancel₀ (hr ⟨y,hv⟩) ?_⟩
  exact hs.unique (hpr.isCompact_preimage isCompact_singleton) hs'

end LocalResiduePairing

end ComplexGeometry
