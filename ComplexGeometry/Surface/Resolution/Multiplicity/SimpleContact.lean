module

import ComplexGeometry.Surface.MinimalModel.Sequence.BlowdownKernel
public import ComplexGeometry.Surface.Blowup.Transform.TotalTransform
import ComplexGeometry.AnalyticSet.Regular.SimpleEquation
import ComplexGeometry.Divisor.Hypersurface.Adjunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# Immersions and simple contacts with the exceptional curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} (s : L.sections)
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

theorem vanishingOrder_pullback_eq_one_iff {b : B} (hz : s.val (i b) = 0) :
    (L.pullback hi).vanishingOrder (L.pullbackSections hi s) b = 1 ↔
      Injective ((sectionDifferential s (i b)).comp (modelDifferential ℂ E i b)) := by
  have hf := L.mem_sections_iff_at_index.mp s.property (i b)
  change curveOrderAt (L.coeff s.val (L.indexAt (i b)) ∘ i) b = 1 ↔ _
  rw [curveOrderAt_eq_one_iff_surjective (hf.comp b (hi b)) (by simp [hz]),
    mfderiv_comp b (hf.mdifferentiableAt (by simp)) ((hi b).mdifferentiableAt (by simp))]
  exact LinearMap.injective_iff_surjective.symm

end LineCocycle

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]

theorem ker_exceptionalSection {p : PointBlowup e a}
    (hp : blowdown e a p = a) :
    (sectionDifferential (exceptionalSection e a) p).ker =
      (modelDifferential E E (blowdown e a) p).ker := by
  have he : p ∈ range (exceptional e a) := by rw [range_exceptional]; exact hp
  obtain ⟨b,rfl⟩ := he
  rw [ker_blowdown]
  exact ((isSmoothHypersurface e a).normalProjection
    (contMDiff_exceptional e a) (injective_mfderiv_exceptional e a)).ker b

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {g : B → PointBlowup e a} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ g)

theorem contact_exceptional_eq_one_iff {b : B} (hb : blowdown e a (g b) = a) :
    ((exceptionalLine e a).pullback hg).vanishingOrder
      ((exceptionalLine e a).pullbackSections hg (exceptionalSection e a)) b = 1 ↔
      Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) (blowdown e a ∘ g) b) := by
  rw [vanishingOrder_pullback_eq_one_iff _ hg ((exceptionalSection_zero_iff e a _).mpr hb),
    mfderiv_comp b ((contMDiff_blowdown e a _).mdifferentiableAt (by simp))
      ((hg b).mdifferentiableAt (by simp))]
  change _ ↔ Injective ((modelDifferential E E (blowdown e a) (g b)).comp
    (modelDifferential ℂ E g b))
  rw [← LinearMap.ker_eq_bot,← LinearMap.ker_eq_bot,LinearMap.ker_comp,
    LinearMap.ker_comp,ker_exceptionalSection e a hb]

end PointBlowup

end ComplexGeometry
