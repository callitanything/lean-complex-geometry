module

public import ComplexGeometry.LineBundle.Log.Scaling
public import ComplexGeometry.LineBundle.Presentation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The two distinguished slices of the scaled logarithm
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle.LogAtlas

open ANNS.LineClass

attribute [local instance] productCharts isManifold_product

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} (u : L.LogAtlas)

def scalingZeroIso :
    (u.scaling.pullback (contMDiff_product_incl (0 : ℂ))).Iso (trivial E X) :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [] with y
    change (Exp (0 * u.log x y y)).val = 1
    rw [zero_mul, exp_zero]
    rfl)

def scalingOneIso :
    (u.scaling.pullback (contMDiff_product_incl (1 : ℂ))).Iso L :=
  isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(u.U x).isOpen.mem_nhds (u.mem x)] with y hy
    change (Exp (1 * u.log x y y)).val = _
    rw [one_mul]
    exact u.exp x y y hy (u.mem y))

end ComplexGeometry.LineCocycle.LogAtlas
