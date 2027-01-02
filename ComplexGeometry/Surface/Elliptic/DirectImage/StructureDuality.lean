module

import ComplexGeometry.Fibration.DirectImage.Sections
import ComplexGeometry.Surface.Fibration.DirectImage.HolomorphicSecondVanishing
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Curve.SerreDuality.Basic
import ComplexGeometry.Fibration.Connected.SingleRegularFiber
import ComplexGeometry.Surface.Elliptic.DirectImage.ImageDuality

/-!
# Top-degree duality for the structure sheaf in genus one
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space B] [PreconnectedSpace X] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)

include hpr hc hg

/-- Canonical sections and the dual of the second cohomology of the
structure sheaf, using image duality over the base curve. -/
theorem elliptic_structure_duality :
    Nonempty ((canonicalLine E X).sections ≃ₗ[ℂ] Dual ℂ (holomorphicCohomology E X 2)) := by
  obtain ⟨R,⟨ρ⟩,⟨φ⟩⟩ := exists_elliptic_image_duality hp hpr e c hd hc hg
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  let l : holomorphicCohomology E X 2 ≃ₗ[ℂ] R.cohomology 1 :=
    (holomorphicSecondDirectImageEquiv hp hpr ha d).trans (moduleCohomologyEquiv 1 ρ.symm)
  exact ⟨((directSectionsEquiv hp φ).symm.trans R.serreDuality).trans l.dualMap⟩

theorem plurigenus_one_eq_finrank_second_of_elliptic :
    plurigenus E X 1 = finrank ℂ (holomorphicCohomology E X 2) := by
  let : CompactSpace X := ⟨by simpa using hpr.isCompact_preimage (isCompact_univ (X := B))⟩
  obtain ⟨l⟩ := elliptic_structure_duality hp hpr e c hd hc hg
  unfold plurigenus
  rw [← canonicalLine_sections,Nat.cast_one,(canonicalLine E X).power_one]
  exact l.finrank_eq.trans (Subspace.dual_finrank_eq (K := ℂ))

end ComplexGeometry
