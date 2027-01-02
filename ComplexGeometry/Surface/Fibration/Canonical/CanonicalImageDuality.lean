module

import ComplexGeometry.Surface.Fibration.Canonical.CanonicalImageCriterion
public import ComplexGeometry.LineBundle.Cohomology.Basic
public import ComplexGeometry.LineBundle.Morphism.Iso
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup

/-!
# The two twists detect duality for all pullbacks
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

variable {κ ν : Type} {A : LineCocycle ℂ B ν} {R : LineCocycle ℂ B κ}
  (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  (hpr : IsProperMap p) (hc : ∀ z, IsConnected (p ⁻¹' {z})) (d : finrank ℂ E = 2)
  (α : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

local notation "C" => R.homLine (canonicalLine ℂ B)

include φ hpr hc d α

/-- The two tests also characterize the existence of complex linear
dualities for all twists from the base. No prescribed pairing is imposed. -/
theorem LineCocycle.canonicalImageIso_iff_pullbackDuality :
    Nonempty (A.Iso C) ↔ ∀ {ι : Type} (L : LineCocycle ℂ B ι),
      Nonempty ((L.pullback hp).Hom (canonicalLine E X) ≃ₗ[ℂ] Dual ℂ ((L.pullback hp).cohomology 2)) := by
  constructor
  · rintro ⟨e⟩ ι L
    exact ⟨L.pullbackDualityOfIso hp φ hpr hc d α e⟩
  · intro h
    have hn {ι : Type} (L : LineCocycle ℂ B ι) :
        Nontrivial ((L.pullback hp).Hom (canonicalLine E X)) ↔
        Nontrivial ((L.pullback hp).cohomology 2) := by
      obtain ⟨u⟩ := h L
      exact u.toEquiv.nontrivial_congr.trans (Module.nontrivial_dual_iff ℂ)
    exact (canonicalImageIso_iff_two_twists hp φ hpr hc d α).mpr
      ⟨(hn A).mp (nontrivial_of_ne _ _ (evaluationHom_ne_zero_of_iso hp α)),
       (hn C).mpr (nontrivial_secondPullback_firstImageDual hp φ hpr hc d)⟩

end ComplexGeometry
