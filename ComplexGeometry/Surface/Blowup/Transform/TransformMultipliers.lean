module

public import ComplexGeometry.LineBundle.Tensor.Map
public import ComplexGeometry.Surface.Exceptional.ExceptionalMultiplicity
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A generating pair of multipliers after an equal twist
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.PointBlowup

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X]
  (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  {ι κ : Type} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

/-- A common exceptional twist cancels in the line of homomorphisms. -/
def transformHom (n : ℕ) (u : L.Hom K) :
    (transformLine e a L n).Hom (transformLine e a K n) :=
  (u.pullback (contMDiff_blowdown e a)).tensorLeft (((exceptionalLine e a).power n).power (-1))

@[simp] theorem transformHom_apply (n : ℕ) (u : L.Hom K) (x : PointBlowup e a) :
    (transformHom e a n u).val x = u.val (blowdown e a x) := rfl

theorem transformHom_generates (n : ℕ)
    (u v : L.Hom K) (huv : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0) (x : PointBlowup e a) :
    (transformHom e a n u).val x ≠ 0 ∨ (transformHom e a n v).val x ≠ 0 :=
  huv (blowdown e a x)

end ComplexGeometry.PointBlowup
