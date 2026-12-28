module

public import ComplexGeometry.Fibration.Parameter.FibreParameter
public import ComplexGeometry.Curve.Germ.CurveGermParameter
public import ComplexGeometry.Manifold.Germ.ScalarGerm

/-!
# The germ of the distinguished equation of a point divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CurveDivisor holomorphicGerms

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [T1Space B] [IsManifold 𝓘(ℂ) ∞ B] (b : B) {D : Opens B} (i : D ≤ (line (point b)).domain b)

theorem fibreParameter_apply (x : D) :
    fibreParameter b i x = curveParameter b x.val := by
  rw [fibreParameter, LineCocycle.localCoeffEquiv_toOpen]
  have he := coeff_distinguished (point b) (point_nonneg b) (a := b) (x := x.val) (i x.property)
  rw [show ((point b) b).toNat = 1 by simp [point, locallyFinsuppWithin.single_apply],
    pow_one] at he
  exact he

theorem ofOpen_fibreParameter (hb : b ∈ D) :
    ofOpen ℂ hb (fibreParameter b i) = parameter b := by
  apply (ofFun_eq_iff (contMDiffAt_extend (fibreParameter b i) hb)
    (contMDiffAt_curveParameter b)).mpr
  filter_upwards [D.isOpen.mem_nhds hb] with x hx
  rw [extend_apply _ hx]
  exact fibreParameter_apply b i ⟨x,hx⟩

end ComplexGeometry
