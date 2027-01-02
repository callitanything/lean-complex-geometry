module

import ComplexGeometry.Torus.SubmersionEuler
import ComplexGeometry.Manifold.Covering.EulerVanishing
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Morse.CWModel
import ComplexGeometry.Torus.Basic
import ComplexGeometry.Torus.TranslationProjection
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Topological Euler characteristic of a surface covered by a torus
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

local instance properSpaceForTorusCoverEuler : ProperSpace E := FiniteDimensional.proper ℂ E

theorem HasTorusCover.eulerChar_eq_zero (h : HasTorusCover E X) (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 := by
  obtain ⟨L,_,_,π,hπ,_⟩ := h
  have := compactSpace_complexTorus L
  have := nontrivial_of_finrank_pos (show 0 < finrank ℂ E by omega)
  have : Nonempty (AddAction.orbitRel.Quotient L E) := ⟨translationProjection L 0⟩
  apply (eulerChar_eq_zero_iff_of_localDiffeomorph hπ).mp
  apply eulerChar_eq_zero_of_submersion_to_quotient d L (p := id) contMDiff_id
  intro x
  rw [mfderiv_id]
  exact surjective_id

theorem IsComplexTorus.eulerChar_eq_zero (h : IsComplexTorus E X) (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.hasTorusCover.eulerChar_eq_zero d

end ComplexGeometry
