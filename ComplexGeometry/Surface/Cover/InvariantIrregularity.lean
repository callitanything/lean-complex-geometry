module

import ComplexGeometry.Fibration.Parallel.InvariantIrregularity
public import ComplexGeometry.Curve.RiemannRoch.Basic
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.GeneralType
public import ComplexGeometry.Topology.FiberBundle.Restriction.TubeInvariants
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Surface.Cover.EulerSign
import ComplexGeometry.Surface.Cover.GeneralType
import ComplexGeometry.Surface.MinimalModel.GeneralTypeAlternative

/-!
# Reduction of the Euler inequality using an invariant class on a finite cover
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module TauCeti

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {r : Y → X}
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : Y → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hg : 0 < curveGenus B) (hr : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ r)
  (h : IsSurfaceOfGeneralType E X)

include hp hs hc hd hg hr h in
/-- One invariant class on one fiber of any connected finite unramified cover
with a submersion to a curve of positive genus suffices for this reduction. -/
theorem IsSurfaceOfGeneralType.model_of_cover_invariant
    (a : ↥(⊤ : Opens B))
    (α : RationalCohomology ↥(p ⁻¹' {a.val}) 1)
    (hf : α ∈ invariantFiberClasses (⟨p,hp.continuous⟩ : C(Y,B)) a 1) (hn : α ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → ∃ (M : MinimalModel E Y), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) Y
  intro he
  have hu := h.of_surjective hr.contMDiff (surjective_of_compact_localDiffeomorph hr)
  have hq := curveGenus_lt_irregularity_of_invariant hp hs hc hd a α hf hn
  apply (hu.model_of_eulerChar_nonpos ((eulerChar_nonpos_iff_of_localDiffeomorph hr).mpr he)).resolve_left
  rintro ⟨_,_,hq',_⟩
  omega

end ComplexGeometry
