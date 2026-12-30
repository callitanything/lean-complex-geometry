module

public import ComplexGeometryHRR.SurfaceMultiplier

@[expose] public section

/-! A local comparison for any chart that reads the two given generators. -/

noncomputable section
open CategoryTheory AtiyahSinger TauCeti ComplexGeometry.DolbeaultRealAtlas
namespace IndexInterop

local notation "W" => RealModel 2
local notation "V" => ℂ × ℂ

theorem center_injective (a : W) :
    Function.Injective (relativeSingularHomologyMap ℤ (planeCenter a)
      (planeCenter_punctured a) 4) := by
  let g : C(V,W) := ⟨fun z ↦ planeReal.symm z + a,
    planeReal.symm.continuous.add continuous_const⟩
  have hg : Set.MapsTo g ({0}ᶜ : Set V) ({a}ᶜ : Set W) := by
    intro v hv hv'
    change planeReal.symm v + a = a at hv'
    exact hv (planeReal.symm.map_eq_zero_iff.mp (add_right_cancel (hv'.trans (zero_add a).symm)))
  have h1 : g.comp (planeCenter a) = ContinuousMap.id W := by
    ext1 u
    change planeReal.symm (planeReal (u - a)) + a = u
    rw [planeReal.symm_apply_apply,sub_add_cancel]
  have h2 : (planeCenter a).comp g = ContinuousMap.id V := by
    ext1 v
    change planeReal (planeReal.symm v + a - a) = v
    rw [add_sub_cancel_right,planeReal.apply_symm_apply]
  exact ((ConcreteCategory.isIso_iff_bijective _).mp
    (isIso_relativeSingularHomologyMap_of_inverse ℤ _ g (planeCenter_punctured a)
      hg h1 h2 4)).1

variable {X : Type} [TopologicalSpace X] [T2Space X]
variable (φ : OpenPartialHomeomorph X W) {x : X} (hx : x ∈ φ.source)

def centeredChart : C(φ.source,V) := (planeCenter (φ x)).comp φ.sourceRestrict

omit [T2Space X] in
theorem centeredChart_zero :
    centeredChart φ (x := x) ⁻¹' {0} ⊆ {⟨x,hx⟩} := by
  intro y hy
  change planeCenter (φ x) (φ.sourceRestrict y) = 0 at hy
  rw [φ.sourceRestrict_apply] at hy
  change planeReal (φ y.val - φ x) = 0 at hy
  exact Subtype.ext (φ.injOn y.property hx (sub_eq_zero.mp (planeReal.map_eq_zero_iff.mp hy)))

include hx in
theorem centeredChart_homology (k : relativeSingularHomology ℤ ({x}ᶜ : Set X) 4) :
    (relativeHomologyIso ℤ ({0}ᶜ : Set V) 4).hom
        (relativeSingularHomologyMap ℤ (planeCenter (φ x)) (planeCenter_punctured (φ x)) 4
          (localHomologyChartEquiv φ x hx 4 k)) =
      localHomologyMap (singularCoefficient ℤ) (centeredChart φ (x := x)) (centeredChart_zero φ hx) 4
        ((relativeHomologyIso ℤ ({⟨x,hx⟩}ᶜ : Set φ.source) 4).hom
          ((localHomologyOpenInclusionEquiv φ.source φ.open_source ⟨x,hx⟩ 4).symm k)) := by
  have hf : Set.MapsTo φ.sourceRestrict ({⟨x,hx⟩}ᶜ : Set φ.source) ({φ x}ᶜ : Set W) :=
    fun y hy h ↦ hy (Subtype.ext (φ.sourceRestrict_preimage hx h))
  rw [← local_natural, ← chart_source_value φ hx 4 k hf]
  exact congrArg (relativeHomologyIso ℤ ({0}ᶜ : Set V) 4).hom
    (relative_comp_value _ _ (centeredChart φ (x := x)) hf (planeCenter_punctured (φ x)) _
      (fun _ ↦ rfl) 4 _)

include hx in
theorem chart_multiplier (k z : relativeSingularHomology ℤ ({x}ᶜ : Set X) 4)
    (hk : localHomologyChartEquiv φ x hx 4 k = euclideanLocalOrientationCycle 4 (φ x))
    (c : LocalOrientation X x 4)
    (hc : (relativeHomologyIso ℤ ({x}ᶜ : Set X) 4).hom z = c.val)
    (hz : localHomologyMap (singularCoefficient ℤ)
        (centeredChart φ (x := x)) (centeredChart_zero φ hx) 4
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨x,hx⟩ 4).symm c).val =
      planeCoreOrigin.val) : k = surfaceMultiplier • z := by
  apply (localHomologyChartEquiv φ x hx 4).injective
  apply center_injective (φ x)
  apply (relativeHomologyIso ℤ ({0}ᶜ : Set V) 4).toLinearEquiv.injective
  let F := (relativeSingularHomologyMap ℤ (planeCenter (φ x)) (planeCenter_punctured (φ x)) 4).hom
  let G := (relativeHomologyIso ℤ ({0}ᶜ : Set V) 4).toLinearEquiv
  change G (F (localHomologyChartEquiv φ x hx 4 k)) =
    G (F (localHomologyChartEquiv φ x hx 4 (surfaceMultiplier • z)))
  rw [map_zsmul, map_zsmul, map_zsmul]
  have val := centeredChart_homology φ hx z
  rw [local_open φ.source φ.open_source ⟨x,hx⟩ 4 z c hc, hz] at val
  exact (congrArg G (congrArg F hk)).trans
    ((congrArg G (recenter_euclidean (φ x))).trans
      (surfaceMultiplier_eq.trans (congrArg (surfaceMultiplier • ·) val.symm)))

end IndexInterop
