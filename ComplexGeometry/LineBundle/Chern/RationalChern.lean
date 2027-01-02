module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomology
import ComplexGeometry.LineBundle.Chern.Operations
import ComplexGeometry.LineBundle.Chern.Periods
public import ComplexGeometry.LineBundle.Chern.Basic
public import ComplexGeometry.LineBundle.Continuous.FlatFrame

/-!
# Rational Chern classes and the period criterion
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace ANNS.CousinData
open ANNS.AlgebraicTopology ANNS.ChapterII.ContinuousAtlas
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  (L : LineCocycle E M ι) (K : LineCocycle E M κ)

/-- The image of the integral first Chern class in rational singular cohomology. -/
def rationalFirstChern : SingularCohomology M ℚ 2 :=
  rationalize M 2 L.firstChern

theorem rationalFirstChern_eq_zero_iff :
    L.rationalFirstChern = 0 ↔ L.AdmitsFlatPresentation :=
  (rationalize_eq_zero_iff L.firstChern).trans L.admitsFlatPresentation_iff_chernPeriods.symm

theorem rationalFirstChern_eq_zero_of_bettiNumber_eq_zero (hb : bettiNumber M 2 = 0) :
    L.rationalFirstChern = 0 :=
  ((bettiNumber_eq_zero_iff_rationalCohomology 2).mp hb).elim _ _

theorem Iso.rationalFirstChern_eq {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    (e : L.Iso K) : L.rationalFirstChern = K.rationalFirstChern :=
  congrArg (rationalize M 2) e.firstChern_eq

/-- The rational first Chern class of a tensor product is the sum of the classes. -/
theorem rationalFirstChern_tensor :
    (L.tensor K).rationalFirstChern = L.rationalFirstChern + K.rationalFirstChern := by
  rw [rationalFirstChern,firstChern_tensor,map_add]
  rfl

variable {F : Type*} {N : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace N] [ChartedSpace F N] [T2Space N] [ParacompactSpace N]
  {f : N → M}
  (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

/-- The rational first Chern class commutes with pullback. -/
theorem rationalFirstChern_pullback :
    (L.pullback hf).rationalFirstChern =
      singularPullback ℚ (⟨f,hf.continuous⟩ : C(N,M)) 2 L.rationalFirstChern := by
  rw [rationalFirstChern,firstChern_pullback,rationalize_pullback]
  rfl

theorem rationalFirstChern_pullback_eq_zero (h : L.rationalFirstChern = 0) :
    (L.pullback hf).rationalFirstChern = 0 := by
  rw [rationalFirstChern_pullback,h,map_zero]

end LineCocycle

end ComplexGeometry
