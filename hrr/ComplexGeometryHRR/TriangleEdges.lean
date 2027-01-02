module

public import ComplexGeometryHRR.EdgeIncrement
public import ComplexGeometryHRR.PlaneSign
public import ComplexGeometry.Topology.Winding.Cochain
public import ANNS.ChapterI.TriangleFaces
public import AtiyahSinger.Topology.ComplexOrientationClass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Topology.Winding.Basic

@[expose] public section

noncomputable section
open Convexity AtiyahSinger ComplexGeometry.Singular unitInterval
open ComplexGeometry.Singular.Winding
namespace IndexInterop

def planePoint (v : StdSimplex ℝ (Fin 3)) : ℂ :=
  ((v.weights 1 : ℝ) : ℂ) - ((v.weights 0 : ℝ) : ℂ) +
    Complex.I * (((v.weights 2 : ℝ) : ℂ) - ((v.weights 0 : ℝ) : ℂ))

def triEdge (i : Fin 3) : I → ℂ :=
  ULift.down ∘ edgeEquiv LiftPlane ((singularSet LiftPlane).δ i complexOrientationTriangle)

theorem triEdge_apply (i : Fin 3) (t : I) :
    triEdge i t = planePoint (StdSimplex.map i.succAbove (StdSimplex.homeomorphI.symm t)) := rfl

theorem triEdge_continuous (i : Fin 3) : Continuous (triEdge i) :=
  continuous_uliftDown.comp (edgeEquiv LiftPlane _).continuous

theorem triEdge_zero (t : I) :
    triEdge 0 t = 1 - (t : ℝ) + Complex.I * (t : ℝ) := by
  rw [triEdge_apply, ANNS.Triangle.face_zero, Homeomorph.apply_symm_apply]
  simp [planePoint]

theorem triEdge_one (t : I) :
    triEdge 1 t = -(1 - (t : ℝ)) + Complex.I * ((t : ℝ) - (1 - (t : ℝ))) := by
  rw [triEdge_apply, ANNS.Triangle.face_one, Homeomorph.apply_symm_apply]
  simp [planePoint]

theorem triEdge_two (t : I) :
    triEdge 2 t = (t : ℝ) - (1 - (t : ℝ)) + Complex.I * (-(1 - (t : ℝ))) := by
  rw [triEdge_apply, ANNS.Triangle.face_two, Homeomorph.apply_symm_apply]
  simp [planePoint]

theorem tri_turns : turn (triEdge 0) = 0 ∧ turn (triEdge 1) = -1 ∧ turn (triEdge 2) = 0 := by
  refine ⟨no_increment (triEdge_continuous 0) ?_,
    slit_increment (triEdge_continuous 1) ?_ ?_ ?_, no_increment (triEdge_continuous 2) ?_⟩
  · intro t
    simp [Complex.slitPlane, triEdge_zero]
    by_cases h : t = 0
    · simp [h]
    · exact Or.inr h
  · intro t
    simp [Complex.slitPlane, triEdge_one]
    by_cases h : (t : ℝ) = 1
    · simp [h]
    · left
      exact lt_of_le_of_ne (show t ≤ 1 from t.property.2) (fun e ↦ h (congrArg Subtype.val e))
  · simp [triEdge_one]
  · simp [triEdge_one]
  · intro t
    simp [Complex.slitPlane, triEdge_two]
    by_cases h : (t : ℝ) = 1
    · simp [h]
    · right
      exact sub_ne_zero.mpr h

end IndexInterop
end
