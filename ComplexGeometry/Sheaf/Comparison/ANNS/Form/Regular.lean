module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Model
import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Tangent
public import ComplexGeometry.Sheaf.HolomorphicForm.Regular
public import ANNS.ChapterIII.HolomorphicOmega
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import ComplexGeometry.Sheaf.Comparison.ANNS.Atlas

/-!
# Regularity of forms in the transferred atlas

In a fixed chart the coordinates of the exterior power differ from the
alternating form by a constant linear equivalence.
-/

@[expose] public noncomputable section

open scoped ContDiff Manifold Topology
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle HolBundle.Presentation
open ComplexGeometry TopologicalSpace IsManifold Filter Module exteriorPower

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (p : ℕ)

theorem good_vector_iff {r : ℕ} (f : M → H r) (x : M) :
    (coordinateAtlas E M e).Good f x ↔ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,H r) ∞ f x := by
  rw [Atlas.good_pi,contMDiffAt_pi_module_iff]
  exact forall_congr' fun i ↦ good_iff E M e (fun y ↦ f y i) x

/-- Coordinates of covectors, as a linear equivalence on the coordinate space. -/
def covectorPack (n : ℕ) : Dual ℂ (H n) ≃ₗ[ℂ] H n :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H n) (F' := ℂ)).trans
    (HolBundle.Presentation.Dual.pack n).toLinearEquiv

theorem covectorPack_apply {n : ℕ} (f : Dual ℂ (H n)) (i : Fin n) :
    covectorPack n f i = f (Pi.single i 1) := by
  have h := Dual.pack_apply (LinearMap.toContinuousLinearMap f) (Pi.single i 1)
  rw [dotProduct_single,mul_one] at h
  exact h

/-- The constant comparison of coordinates and alternating forms. -/
def formCoordinates : H (n.choose p) ≃ₗ[ℂ] (E [⋀^Fin p]→L[ℂ] ℂ) :=
  ((Exterior.pack n p).symm.trans ((covectorPack n).exteriorPower p).symm).trans (formModelEquiv E e p)

omit [FiniteDimensional ℂ E] in
theorem formCoordinates_pack (w : ⋀[ℂ]^p (Dual ℂ (H n))) :
    formCoordinates E e p (Exterior.pack n p (exteriorPower.map p (covectorPack n).toLinearMap w)) =
      formModelEquiv E e p w := by
  change formModelEquiv E e p (((covectorPack n).exteriorPower p).symm
    ((Exterior.pack n p).symm (Exterior.pack n p ((covectorPack n).exteriorPower p w)))) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

/-- The alternating form with the values of an element of the exterior power. -/
def formValue (w : ∀ y, (Tangent.forms (pure E M e) p).V y) (y : M) : E [⋀^Fin p]→L[ℂ] ℂ :=
  formModelEquiv E e p (w y)

theorem formCoordinates_read (a y : M) (ha : y ∈ (chartAt E a).source)
    (w : ∀ y, (Tangent.forms (pure E M e) p).V y) :
    formCoordinates E e p ((Tangent.forms (pure E M e) p).data.read a y (w y)) =
      HolomorphicForm.inFrame (formValue E M e p w) a y := by
  let P := (Tangent.bundle (pure E M e)).data
  have hy : y ∈ P.U a := inCoord E M e ha
  have hr : (Tangent.cotangent (pure E M e)).data.read a y =
      (covectorPack n).toLinearMap.comp (P.write a y).dualMap := by
    apply LinearMap.ext
    intro f
    exact (HolBundle.Presentation.Dual.coordinates P).read_eq (i := a) hy f
  have hf : (Tangent.forms (pure E M e) p).data.read a y (w y) =
      Exterior.pack n p (exteriorPower.map p ((Tangent.cotangent (pure E M e)).data.read a y) (w y)) :=
    (Exterior.coordinates (Tangent.cotangent (pure E M e)).data p).read_eq (i := a) hy (w y)
  rw [hf,hr,exteriorPower.map_comp,LinearMap.comp_apply,formCoordinates_pack]
  ext v
  rw [formModelEquiv_apply,HolomorphicForm.inFrame_apply]
  refine (pairingDual_map_dualMap (P.write a y) (w y) (ιMulti ℂ p (e ∘ v))).trans ?_
  rw [map_apply_ιMulti]
  refine Eq.trans ?_ (formModelEquiv_apply e (w y) _).symm
  congr 2
  funext i
  exact (tangent_write E M e a y ha (e (v i))).trans (by
    rw [e.symm_apply_apply]
    rfl)

/-- The two notions of holomorphy agree at every point. -/
theorem good_forms_iff (w : ∀ y, (Tangent.forms (pure E M e) p).V y) (x : M) :
    (Tangent.forms (pure E M e) p).data.Good w x ↔
      HolomorphicForm.RegularAt (formValue E M e p w) x := by
  let F := Tangent.forms (pure E M e) p
  let K := (formCoordinates E e p).toContinuousLinearEquiv
  have hx : x ∈ F.data.U x := (pure E M e).mem x
  have he : HolomorphicForm.inFrame (formValue E M e p w) x =ᶠ[𝓝 x]
      K ∘ fun y ↦ F.data.read x y (w y) := by
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    exact (formCoordinates_read E M e p x y hy w).symm
  rw [F.data.good_iff (i := x) hx,good_vector_iff]
  exact (HolomorphicForm.contMDiffAt_equiv_comp_iff K).symm.trans he.symm.contMDiffAt_iff

end ComplexGeometry.ANNSComparison
