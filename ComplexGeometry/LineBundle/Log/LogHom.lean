module

public import ComplexGeometry.LineBundle.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import ComplexGeometry.LineBundle.Log.LogClass
public import ComplexGeometry.LineBundle.Morphism.Basic

/-!
# Subtracting systems of logarithms on a common refinement
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology ANNS.LineClass

namespace ComplexGeometry

namespace LineCocycle.LogAtlas

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (u : L.LogAtlas) (v : K.LogAtlas)

def hom : (L.homLine K).LogAtlas where
  U i := u.U i ⊓ v.U i
  mem i := ⟨u.mem i, v.mem i⟩
  le i := by
    intro x hx
    exact ⟨u.le i hx.1, v.le i hx.2⟩
  log i j x := v.log i j x - u.log i j x
  regular i j := by
    have hv : (↑(u.U i ⊓ v.U i) ∩ ↑(u.U j ⊓ v.U j) : Set M) ⊆
        (↑(v.U i) ∩ ↑(v.U j) : Set M) := fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
    have hu : (↑(u.U i ⊓ v.U i) ∩ ↑(u.U j ⊓ v.U j) : Set M) ⊆
        (↑(u.U i) ∩ ↑(u.U j) : Set M) := fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩
    exact ((v.regular i j).mono hv).sub ((u.regular i j).mono hu)
  exp i j x hi hj := by
    rw [ANNS.LineClass.exp_sub]
    change (Exp (v.log i j x)).val / (Exp (u.log i j x)).val = _
    rw [v.exp i j x hi.2 hj.2, u.exp i j x hi.1 hj.1]
    simp [homLine, tensor, power, div_eq_mul_inv, mul_comm]
  add i j k x hi hj hk := by
    have hu := u.add i j k x hi.1 hj.1 hk.1
    have hv := v.add i j k x hi.2 hj.2 hk.2
    linear_combination hv - hu

end LineCocycle.LogAtlas

end ComplexGeometry
