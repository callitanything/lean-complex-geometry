module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectLineHom
public import ComplexGeometry.Surface.Fibration.DirectImage.PullbackDual
public import ComplexGeometry.LineBundle.Morphism.Opposite

/-!
# Two pullback tests for the canonical direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] [CompactSpace B] [ConnectedSpace B]

open Module LineCocycle

variable {κ ι ν : Type*} (L : LineCocycle ℂ B ι) {A : LineCocycle ℂ B ν} {R : LineCocycle ℂ B κ}
  (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : finrank ℂ E = 2)
  (α : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

local notation "C" => R.homLine (canonicalLine ℂ B)

/-- Transport a chosen identification of the canonical direct image
to duality for each line pulled back from the base. -/
def LineCocycle.pullbackDualityOfIso (e : A.Iso C) :
    (L.pullback hp).Hom (canonicalLine E X) ≃ₗ[ℂ] Dual ℂ ((L.pullback hp).cohomology 2) :=
  ((L.directLineHomEquiv hp α).symm.trans
    ((LineCocycle.Iso.refl (L.power (-1))).tensor e).sectionsEquivComplex).trans
      (L.secondPullbackDual hp φ hpr hc d)

include φ hpr hc d α

/-- Two nonvanishing tests characterize the isomorphism class.
The first uses the canonical direct image and the second uses
the dual of the first image tensored with the base canonical line. -/
theorem LineCocycle.canonicalImageIso_iff_two_twists :
    Nonempty (A.Iso C) ↔ Nontrivial ((A.pullback hp).cohomology 2) ∧
      Nontrivial (((C).pullback hp).Hom (canonicalLine E X)) := by
  rw [nonempty_iso_iff_nontrivial_hom, A.nontrivial_secondPullback_iff hp φ hpr hc d]
  exact and_congr_right fun _ ↦ ((C).directLineHomEquiv hp α).toEquiv.nontrivial_congr

omit α in
/-- Curve duality supplies nonvanishing on the cohomology side of the second test. -/
theorem LineCocycle.nontrivial_secondPullback_firstImageDual :
    Nontrivial (((C).pullback hp).cohomology 2) :=
  ((C).nontrivial_secondPullback_iff hp φ hpr hc d).mpr
    (nonempty_iso_iff_nontrivial_hom.mp ⟨LineCocycle.Iso.refl C⟩).1

end ComplexGeometry
