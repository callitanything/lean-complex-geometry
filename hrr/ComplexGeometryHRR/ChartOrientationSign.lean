module

public import ComplexGeometryHRR.ChartSourceValue
public import ComplexGeometryHRR.OrientationSign
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# The sign between two local orientations of a manifold

A chart that carries one local class to the positive simplex and another to the generator chosen
by TauCeti shows that the two classes differ by the common sign.
-/

noncomputable section
namespace IndexInterop

open CategoryTheory AtiyahSinger TauCeti


variable {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ}

local notation "W" => EuclideanSpace ℝ (Fin (m + 1))

/-- Translation of a point of the model to the origin. -/
def modelCenter (a : W) : C(W, W) := ⟨fun u ↦ u - a, continuous_id.sub continuous_const⟩

theorem modelCenter_punctured (a : W) :
    Set.MapsTo (modelCenter a) ({a}ᶜ : Set W) ({0}ᶜ : Set W) :=
  fun _ hu h ↦ hu (sub_eq_zero.mp h)

theorem modelCenter_cycle (a : W) :
    relativeSingularHomologyMap ℤ (modelCenter a) (modelCenter_punctured a) (m + 1)
      (euclideanLocalOrientationCycle (m + 1) a) =
        realOrientationCycle (signBasis m) (signBasis m).orientation := by
  let f : C(W, W) := ⟨fun u ↦ a + u, continuous_const.add continuous_id⟩
  have hf : Set.MapsTo f {v | v ≠ 0} ({a}ᶜ : Set W) :=
    fun _ h h0 ↦ h (add_left_cancel (h0.trans (add_zero a).symm))
  let i := ContinuousLinearEquiv.refl ℝ W
  refine (relative_comp_value f (modelCenter a) (⟨i, i.continuous⟩ : C(W, W)) hf
    (modelCenter_punctured a) (fun _ hv ↦ hv) (fun u ↦ add_sub_cancel_left a u) (m + 1) _).trans ?_
  refine (realOrientationCycle_map (signBasis m) (signBasis m).orientation i).trans ?_
  have hi : i.toLinearEquiv = LinearEquiv.refl ℝ W := rfl
  rw [hi, Orientation.map_refl, Equiv.refl_apply]
  exact realOrientationCycle_basis_independent _ _ _

theorem modelCenter_injective (a : W) : Function.Injective
    (relativeSingularHomologyMap ℤ (modelCenter a) (modelCenter_punctured a) (m + 1)) := by
  let g : C(W, W) := ⟨fun z ↦ z + a, continuous_id.add continuous_const⟩
  have hg : Set.MapsTo g ({0}ᶜ : Set W) ({a}ᶜ : Set W) :=
    fun _ hv hv' ↦ hv (add_right_cancel (hv'.trans (zero_add a).symm))
  exact ((ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_relativeSingularHomologyMap_of_inverse ℤ _ g (modelCenter_punctured a) hg
      (ContinuousMap.ext fun u ↦ sub_add_cancel u a)
      (ContinuousMap.ext fun u ↦ add_sub_cancel_right u a) (m + 1))).1

/-- A chart moved so that the value at `x` is the origin. -/
def modelChart (φ : OpenPartialHomeomorph X W) (x : X) : C(φ.source, W) :=
  ⟨fun y ↦ φ y - φ x, φ.continuousOn.domRestrict.sub continuous_const⟩

omit [T2Space X] in
theorem modelChart_zero (φ : OpenPartialHomeomorph X W) {x : X} (hx : x ∈ φ.source) :
    modelChart φ x ⁻¹' {0} ⊆ {⟨x, hx⟩} := φ.preimage_sub_zero_subset hx

/-- A class that a chart reads as the positive simplex is the common sign times a class that the
chart reads as the generator chosen by TauCeti. -/
theorem chart_orientationSign (φ : OpenPartialHomeomorph X W) {x : X} (hx : x ∈ φ.source)
    (k z : relativeSingularHomology ℤ ({x}ᶜ : Set X) (m + 1))
    (hk : localHomologyChartEquiv φ x hx (m + 1) k = euclideanLocalOrientationCycle (m + 1) (φ x))
    (c : LocalOrientation X x (m + 1))
    (hc : (relativeHomologyIso ℤ ({x}ᶜ : Set X) (m + 1)).hom z = c.val)
    (hz : localHomologyMap (singularCoefficient ℤ) (modelChart φ x)
        (modelChart_zero φ hx) (m + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x, hx⟩
          (m + 1)).symm c).val = (signGenerator m).val) :
    k = orientationSign m • z := by
  apply (localHomologyChartEquiv φ x hx (m + 1)).injective
  apply modelCenter_injective (φ x)
  apply (relativeHomologyIso ℤ ({0}ᶜ : Set W) (m + 1)).toLinearEquiv.injective
  let F := (relativeSingularHomologyMap ℤ (modelCenter (φ x)) (modelCenter_punctured (φ x))
    (m + 1)).hom
  let G := (relativeHomologyIso ℤ ({0}ᶜ : Set W) (m + 1)).toLinearEquiv
  change G (F (localHomologyChartEquiv φ x hx (m + 1) k)) =
    G (F (localHomologyChartEquiv φ x hx (m + 1) (orientationSign m • z)))
  rw [map_zsmul, map_zsmul, map_zsmul]
  have hf : Set.MapsTo φ.sourceRestrict ({⟨x, hx⟩}ᶜ : Set φ.source) ({φ x}ᶜ : Set W) :=
    fun y hy h ↦ hy (Subtype.ext (φ.sourceRestrict_preimage hx h))
  have hv : G (F (localHomologyChartEquiv φ x hx (m + 1) z)) = (signGenerator m).val := by
    refine Eq.trans ?_ hz
    rw [← local_open φ.source φ.open_source ⟨x, hx⟩ (m + 1) z c hc, ← local_natural,
      ← chart_source_value φ hx (m + 1) z hf]
    exact congrArg G (relative_comp_value _ _ (modelChart φ x) hf (modelCenter_punctured (φ x)) _
      (fun y ↦ congrArg (· - φ x) (φ.sourceRestrict_apply y)) (m + 1) _)
  rw [hv, ← orientationSign_model]
  exact congrArg G ((congrArg F hk).trans (modelCenter_cycle (φ x)))

end IndexInterop
