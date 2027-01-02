module

import ComplexGeometry.Manifold.VectorField.GluingVelocity
import ComplexGeometry.Surface.Elliptic.Flow.VerticalVectorExtension
import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import ComplexGeometry.Surface.Fibration.Primitive.PrimitiveCorrection
public import ComplexGeometry.Surface.Fibration.VerticalField.VerticalVector
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# The holomorphic vertical field in each base frame
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)

include hU in
theorem dense_nonzero_vertical_form : Dense {x | U.val x ≠ 0} := by
  apply ((dense_regularValues_curve_of_isClosedMap hp hp.continuous.isClosedMap).preimage
    (isOpenMap_of_surjective_to_curve hp hs)).mono
  intro y hy
  exact hU.ne_zero_of_regular hy

include hU in
theorem exists_verticalField (i : κ) :
    ∃ V : X → E, ∀ x, p x ∈ R.domain i →
      IsHolomorphicVectorFieldAt V x ∧
      (V x ≠ 0 ↔ Surjective (sectionDifferential (primitiveFiberSection hp hs (p x)) x)) ∧
      (U.val x ≠ 0 → V x = verticalVector hp R U e i x) := by
  apply exists_vectorField_of_chart_extensions ((R.domain i).isOpen.preimage hp.continuous)
    (dense_nonzero_vertical_form hp hs R U hU) (verticalVector hp R U e i)
    (fun x v ↦ v ≠ 0 ↔ Surjective (sectionDifferential (primitiveFiberSection hp hs (p x)) x))
  intro x hx
  obtain ⟨W,hw,hx',he⟩ := exists_verticalVector_extension hp hs R U hU e (x := x) (i := i) hx
  refine ⟨W,hw,hx',?_⟩
  filter_upwards [he,(chartAt E x).open_source.mem_nhds (mem_chart_source _ _)] with y hy hy'
  exact hy hy'

/-- The holomorphic continuation of the normalized velocity over the inverse
image of the `i`-th base frame. Values outside this open are unspecified. -/
def verticalField (i : κ) : X → E := (exists_verticalField hp hs R U hU e i).choose

variable {i : κ} {x : X}

theorem holomorphic_verticalField (hi : p x ∈ R.domain i) :
    IsHolomorphicVectorFieldAt (verticalField hp hs R U hU e i) x :=
  ((exists_verticalField hp hs R U hU e i).choose_spec x hi).1

theorem verticalField_ne_zero_iff (hi : p x ∈ R.domain i) :
    verticalField hp hs R U hU e i x ≠ 0 ↔
      Surjective (sectionDifferential (primitiveFiberSection hp hs (p x)) x) :=
  ((exists_verticalField hp hs R U hU e i).choose_spec x hi).2.1

theorem verticalField_eq (hi : p x ∈ R.domain i) (hu : U.val x ≠ 0) :
    verticalField hp hs R U hU e i x = verticalVector hp R U e i x :=
  ((exists_verticalField hp hs R U hU e i).choose_spec x hi).2.2 hu

theorem verticalField_ne_zero_of_regular (hi : p x ∈ R.domain i)
    (hd : ∀ y, p y = p x → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y)) :
    verticalField hp hs R U hU e i x ≠ 0 := by
  rw [verticalField_eq hp hs R U hU e hi (hU.ne_zero_of_regular hd)]
  exact verticalVector_ne_zero hp R U e hi (hU.ne_zero_of_regular hd) (hd x rfl)

end ComplexGeometry
