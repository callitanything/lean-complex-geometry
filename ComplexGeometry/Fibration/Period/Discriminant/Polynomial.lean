module

public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Analysis.Lattice.Sum.InversePowers
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The weight twelve polynomial in the fourth and sixth lattice sums
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry



/-- Discriminant in the normalization of `PeriodPair.g₂` and `PeriodPair.g₃`. -/
def periodDiscriminant (x y : ℂ) : ℂ := (60 * x) ^ 3 - 27 * (140 * y) ^ 2

theorem periodDiscriminant_eq (P : PeriodPair) :
    periodDiscriminant (latticeSum P.lattice 4) (latticeSum P.lattice 6) =
      P.g₂ ^ 3 - 27 * P.g₃ ^ 2 := rfl

theorem periodDiscriminant_scale (a x y : ℂ) :
    periodDiscriminant (a ^ (-4 : ℤ) * x) (a ^ (-6 : ℤ) * y) =
      a ^ (-12 : ℤ) * periodDiscriminant x y := by
  simp only [periodDiscriminant,zpow_neg,zpow_ofNat,← inv_pow]
  ring

namespace LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (R : LineCocycle E X ι)

theorem coeff_periodDiscriminant (s t : X → ℂ) (i : ι) (x : X) :
    (R.power (-12)).coeff (fun y ↦ periodDiscriminant (s y) (t y)) i x =
      periodDiscriminant ((R.power (-4)).coeff s i x) ((R.power (-6)).coeff t i x) :=
  (periodDiscriminant_scale (R.factor (R.indexAt x) i x) (s x) (t x)).symm

/-- Apply the discriminant polynomial to two sections in the given frames. -/
def periodDiscriminantSection (s : (R.power (-4)).sections) (t : (R.power (-6)).sections) :
    (R.power (-12)).sections := by
  refine ⟨fun y ↦ periodDiscriminant (s.val y) (t.val y),?_⟩
  rw [mem_sections_iff]
  intro i
  simp only [show (R.power (-12)).coeff (fun y ↦ periodDiscriminant (s.val y) (t.val y)) i =
    fun x ↦ periodDiscriminant ((R.power (-4)).coeff s.val i x)
      ((R.power (-6)).coeff t.val i x) from funext (R.coeff_periodDiscriminant _ _ i)]
  exact ((contMDiffOn_const.mul (s.property i)).pow 3).sub
    (contMDiffOn_const.mul ((contMDiffOn_const.mul (t.property i)).pow 2))

theorem coeff_periodDiscriminantSection (s : (R.power (-4)).sections)
    (t : (R.power (-6)).sections) (i : ι) (x : X) :
    (R.power (-12)).coeff (R.periodDiscriminantSection s t).val i x =
      periodDiscriminant ((R.power (-4)).coeff s.val i x) ((R.power (-6)).coeff t.val i x) :=
  R.coeff_periodDiscriminant s.val t.val i x

end LineCocycle

end ComplexGeometry
