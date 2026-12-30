module

public import AtiyahSinger.Geometry.TangentCohomologyOrientation
public import AtiyahSinger.Topology.RealOrientationClass
public import AtiyahSinger.Topology.LocalHomologyChart

@[expose] public section

/-! Compare the actual tangent cohomology orientation with the one
transported along a single positively oriented coordinate map. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger Bundle CategoryTheory
open scoped Bundle Manifold ContDiff

variable {m : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin m)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem affine_positive_cycle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V ≃L[ℝ] W) (a : W) :
    let d := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map L.symm.toLinearEquiv
    relativeSingularHomologyMap ℤ
      (⟨fun v : V ↦ a + L v, continuous_const.add L.continuous⟩ : C(V, W))
      (A := {v : V | v ≠ 0}) (B := ({a}ᶜ : Set W))
      (fun _ hv h ↦ hv (L.injective
        ((add_left_cancel (h.trans (add_zero _).symm)).trans (map_zero _).symm))) m
      (realOrientationCycle d d.orientation) = euclideanLocalOrientationCycle m a := by
  intro d
  let f : C(V, W) := ⟨L, L.continuous⟩
  let t : C(W, W) := ⟨fun v ↦ a + v, continuous_const.add continuous_id⟩
  have hf : Set.MapsTo f {v : V | v ≠ 0} {v : W | v ≠ 0} :=
    fun _ hv h ↦ hv (L.injective (h.trans L.map_zero.symm))
  have ht : Set.MapsTo t {v : W | v ≠ 0} ({a}ᶜ : Set W) :=
    fun _ hv h ↦ hv (add_left_cancel (h.trans (add_zero _).symm))
  have he : d.map L.toLinearEquiv = (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
    apply DFunLike.ext _ _
    intro j
    exact L.apply_symm_apply _
  have hcomp :
      relativeSingularHomologyMap ℤ (t.comp f) (ht.comp hf) m =
        relativeSingularHomologyMap ℤ f hf m ≫ relativeSingularHomologyMap ℤ t ht m := by
    unfold relativeSingularHomologyMap
    rw [← HomologicalComplex.homologyMap_comp, ← relativeSingularChainsMap_comp]
  have hm := realOrientationCycle_map_basis d L
  rw [he] at hm
  change relativeSingularHomologyMap ℤ (t.comp f) (ht.comp hf) m
    (realOrientationCycle d d.orientation) = _
  rw [hcomp, ConcreteCategory.comp_apply]
  exact congrArg (relativeSingularHomologyMap ℤ t ht m) hm

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ X] [T2Space X]

local notation "T" => (TangentSpace 𝓘(ℝ, W) : X → Type)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem positive_tangent_class (g : SmoothTangentMetric (n := m) (M := X))
    (O : HomologicalOrientation m X) (x : X)
    (hx : localHomologyChartEquiv (chartAt W x) x (mem_chart_source W x) m
      (O.localGenerator x 1) = euclideanLocalOrientationCycle m (chartAt W x x)) :
    letI : RiemannianBundle T := ⟨g.toRiemannianMetric⟩
    let L := VectorBundle.continuousLinearEquivAt ℝ W T x
    let d := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map L.symm.toLinearEquiv
    (tangentCohomologyOrientation g O).fiberClass x = realOrientationClass d d.orientation := by
  let : RiemannianBundle T := ⟨g.toRiemannianMetric⟩
  let L := VectorBundle.continuousLinearEquivAt ℝ W T x
  let d := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.map L.symm.toLinearEquiv
  have hc : (tangentLocalHomologyEquiv x).symm (O.localGenerator x 1) =
      realOrientationCycle d d.orientation := by
    apply (tangentLocalHomologyEquiv x).injective
    rw [LinearEquiv.apply_symm_apply]
    apply (localHomologyChartEquiv (chartAt W x) x (mem_chart_source W x) m).injective
    rw [hx, tangentLocalHomologyEquiv_chartAt]
    exact (affine_positive_cycle L (chartAt W x x)).symm
  apply (existsUnique_tangentCohomologyFiberClass O x).unique
  · exact tangentCohomologyOrientation_evaluation g O x
  · unfold tangentCohomologyFiberEvaluation
    rw [hc]
    exact realOrientationClass_evaluation d d.orientation

end IndexInterop
