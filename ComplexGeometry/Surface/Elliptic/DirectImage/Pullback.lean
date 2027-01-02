module

import ComplexGeometry.Surface.Fibration.DirectImage.PullbackLeray
import ComplexGeometry.Surface.Fibration.DirectImage.FirstImageLine
public import ComplexGeometry.Sheaf.Constant.Holomorphic.HolomorphicFirstValue
public import ComplexGeometry.Surface.Elliptic.Fibers
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PicardGroup
import ComplexGeometry.Fibration.Connected.SingleRegularFiber

/-!
# Projection and Leray for a genus one fibration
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
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))

open Module LineCocycle HolomorphicModule

include hpr hc in
/-- A single regular fiber of genus one gives one line working
simultaneously for every twist from the compact base. -/
theorem exists_elliptic_pullback_comparison [CompactSpace B]
    (hg : (regularFiberAtlas e hp c hd).genus = 1) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      ∀ {ι : Type*} (L : LineCocycle ℂ B ι),
        Nonempty ((R.tensor L).moduleSheaf ≅ higherDirectImage hp (L.pullback hp).moduleSheaf 1) ∧
        Nonempty ((L.pullback hp).cohomology 2 ≃ₗ[ℂ] (R.tensor L).cohomology 1) := by
  obtain ⟨R,⟨φ⟩⟩ := exists_firstImageLine_of_genus_one hp hpr e c hd hc hg
  have d : finrank ℂ E = 2 := by rw [e.finrank_eq,finrank_prod]; simp
  have ha (b : B) := (isPathConnected_fiber_of_one_regularFiber hp hpr hd hc b).isConnected
  exact ⟨R,⟨φ⟩,fun L ↦ ⟨⟨L.pullbackProjectionIso hp 1 φ⟩,
    ⟨L.secondPullbackEquiv hp φ hpr ha d⟩⟩⟩

end ComplexGeometry
