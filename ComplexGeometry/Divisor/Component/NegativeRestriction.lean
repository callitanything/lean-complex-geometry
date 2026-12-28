module

public import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection
public import ComplexGeometry.Curve.Degree.NonpositiveDegree

/-!
# Fixed components detected by negative restriction degree
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {i : B → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

@[simp]
theorem degreeOnCurve_homLine (L : LineCocycle E X ι) (K : LineCocycle E X κ) :
    (L.homLine K).degreeOnCurve hi = K.degreeOnCurve hi - L.degreeOnCurve hi := by
  simp [homLine,sub_eq_add_neg,add_comm]

theorem section_eq_zero_of_degreeOnCurve_neg (t : K.sections)
    (h : K.degreeOnCurve hi < 0) : ∀ x ∈ range i, t.val x = 0 := by
  have hz : K.pullbackSections hi t = 0 :=
    by_contra fun hn ↦ h.not_ge (degree_nonneg_of_section hn)
  rintro _ ⟨b,rfl⟩
  exact congrArg (fun u : (K.pullback hi).sections ↦ u.val b) hz

theorem IsDefiningSection.dividesSection_of_degreeOnCurve_neg
    [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (hs : IsDefiningSection s (range i))
    (t : K.sections) (h : K.degreeOnCurve hi < 0) :
    DividesSection s t :=
  (hs.dividesSection_iff e).mpr (section_eq_zero_of_degreeOnCurve_neg hi t h)

end LineCocycle

end ComplexGeometry
