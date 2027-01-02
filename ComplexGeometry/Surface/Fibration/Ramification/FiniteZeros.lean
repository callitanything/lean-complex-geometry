module

import ComplexGeometry.Surface.Fibration.Ramification.TangentMap
import ComplexGeometry.Surface.Elliptic.Vertical.SingularSupports
public import ComplexGeometry.Surface.Fibration.Ramification.RelativeTangent
import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Isolated zeros after cancellation and the submersion criterion
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] (hS : S = p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}) (d : finrank ℂ E = 2)

include hS d in
/-- The critical locus is the union of the repeated components and the
zeros of the remaining tangent map. The two sets may intersect. -/
theorem exists_relativeTangent_finite_zeros :
    let L := relativeTangentLine hp hs S
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) ↔
        (verticalRamificationSection hp hs S).val x ≠ 0 ∧ V x ≠ 0) ∧
      ∀ x, V x = 0 → p x ∈ S ∧ x ∉ hypersurfaceRegularLocus E (p ⁻¹' {p x}) := by
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  obtain ⟨V,hV,hn,he⟩ := exists_relativeTangent_map hp hs S e hS
  have hz (x : X) (hx : V x = 0) : p x ∈ S ∧ x ∉ hypersurfaceRegularLocus E (p ⁻¹' {p x}) :=
    not_imp.mp fun h ↦ hn x h hx
  refine ⟨V,hV,(finite_singular_fiber_supports hp hs S d).subset (fun x ↦ hz x),?_,hz⟩
  intro x
  change Surjective (modelDifferential E ℂ p x) ↔ _
  rw [LinearMap.surjective_iff_ne_zero, ← (surfaceVector e).map_ne_zero_iff,
    ← he x]
  exact smul_ne_zero_iff (R := ℂ) (M := E)

end ComplexGeometry
