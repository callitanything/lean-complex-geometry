module

public import ComplexGeometryHRR.LineChern
public import ComplexGeometryHRR.AbsoluteTransport
public import ComplexGeometry.LineBundle.Euler.UniversalChernSign
public import ComplexGeometry.LineBundle.Chern.Comparison
public import ComplexGeometry.LineBundle.Euler.LineEulerClass

public section

noncomputable section
open Bundle Module CategoryTheory TauCeti AtiyahSinger
open ComplexGeometry ComplexGeometry.Singular
namespace IndexInterop

variable {X : Type} [TopologicalSpace X] {ι : Type*}

local instance normOnFiber (Z : VectorBundleCore ℂ X ℂ ι) (x : X) :
    NormedAddCommGroup (Z.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

local instance scalarsOnFiber (Z : VectorBundleCore ℂ X ℂ ι) (x : X) :
    NormedSpace ℂ (Z.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  (L : LineCocycle E X ι)

local instance : TopologicalSpace (TotalSpace Unit L.bundleCore.Fiber) :=
  unitTopology L.bundleCore.Fiber
local instance : ComplexBundle.IsFiniteRank L.bundleCore.Fiber := line_finite L.bundleCore.Fiber

/-- The integral first Chern class of the complex line bundle defined by the cocycle. The base
is in `Type` to match `LineCocycle.eulerClass` and the integral cohomology comparison. -/
@[expose] def indexChern : singularCohomology ℤ X 2 :=
  AtiyahSinger.firstChernClass L.bundleCore.Fiber (line_rank L.bundleCore.Fiber)

/-- The first Chern class is `lineSign` times the Euler class of the underlying oriented real plane
bundle. The sign is `-1` by `line_sign_value`, and `index_chern_euler` states the result with this
value. The base is in `Type` as required by `LineCocycle.eulerClass`. -/
theorem cocycle_euler : indexChern L = lineSign • L.eulerClass := by
  unfold indexChern
  rw [line_chern, absolute_forget]
  rfl

theorem smul_opposite {G : Type} [AddCommGroup G] (k : ℤ) (x : G) :
    k • -x = (-k) • x := by rw [smul_neg, neg_smul]

/-- The integral Chern class comparison for a line cocycle over a connected, locally compact,
second-countable Hausdorff space. The base is in `Type` to match `LineCocycle.firstChernLift`. -/
theorem cocycle_chern [T2Space X] [ConnectedSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] :
    indexChern L = (-lineSign) • L.firstChernLift := by
  unfold indexChern
  rw [line_chern, absolute_transport]
  have h := L.firstChernLift_eq_neg_eulerClass_of_connected
  have h' : (integralEvaluationEquiv X 2).symm L.eulerClass = -L.firstChernLift := by
    apply (integralEvaluationEquiv X 2).injective
    rw [LinearEquiv.apply_symm_apply, map_neg, h, neg_neg]
  change lineSign • (integralEvaluationEquiv X 2).symm L.eulerClass = _
  rw [h']
  exact smul_opposite lineSign L.firstChernLift

end IndexInterop
end
