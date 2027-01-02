module

public import ANNS.ChapterII.CechBaseSingular
import ComplexGeometry.Algebra.GroupAction.TranslationRetraction
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative
import ComplexGeometry.Sheaf.Period.Exponential.LocallyConstantPrimitive
import ComplexGeometry.Sheaf.Comparison.Real.CechRealInjection

/-!
# Injectivity under change of constant coefficients in degree one
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

variable {X Y : TopCat.{0}} {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
  (k : P →ₗ[ℤ] Q) (hk : Function.Injective k)

include hk

/-- No separation or local contractibility is required of the space. -/
theorem injective_constant_coefficient_one (X : TopCat.{0}) :
    Function.Injective (Sheaf.H.map (coefficient X k) 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨U, hU, hu, z, hz, rfl⟩ := exists_centered_cech_one (GX X P) y
  have hclosed : d (GX X Q) U 1 (cm U (coefficient X k) 1 z) = 0 := by
    rw [d_cm, hz, map_zero]
  have hzero : kappa (GX X Q) 1 hu (cl (cm U (coefficient X k) 1 z) hclosed) = 0 := by
    rw [← cl_cm, kappa_natural]
    exact hy
  have hz' : cl (cm U (coefficient X k) 1 z) hclosed = 0 := by
    apply degree_one_inj (GX X Q) hu
    simpa only [map_zero] using hzero
  obtain ⟨u, he⟩ := (cl_zero_iff _ _).mp hz'
  obtain ⟨r, _, hr⟩ := exists_translation_retraction k.toAddMonoidHom hk
  let g (i : _) := point (GX X Q).obj U u i le_rfl
  have hprim : ∃ v : A (GX X P) U 0, d (GX X P) U 0 v = z := by
    apply exists_primitive_of_locallyConstant (fun i x ↦ r ((g i).val x))
      (fun i ↦ (g i).property.comp r)
    intro V i j hi hj x
    apply hr
    have he' : edge (GX X Q).obj U (cm U (coefficient X k) 1 z) i j hi hj =
        (coefficient X k).hom.app (op V) (edge (GX X P).obj U z i j hi hj) := by
      unfold edge part
      rw [cm_apply]
      exact ConcreteCategory.congr_hom ((coefficient X k).hom.naturality (homOfLE _).op) _ |>.symm
    have hd := delta_zero (GX X Q).obj U u i j hi hj
    change edge (GX X Q).obj U (d (GX X Q) U 0 u) i j hi hj = _ at hd
    rw [he, he'] at hd
    have hv := congrArg (fun s ↦ s.val x) hd
    exact hv.symm
  have hz'' : cl z hz = 0 := (cl_zero_iff z hz).mpr hprim
  rw [hz'', map_zero]

theorem injective_pullConstant_of_coeff (f : Y ⟶ X)
    (h : Function.Injective (BaseMap.pullConstant f Q 1)) :
    Function.Injective (BaseMap.pullConstant f P 1) := by
  intro x y hxy
  apply (injective_constant_coefficient_one k hk X)
  apply h
  rw [BaseMap.pullConstant_coeff, BaseMap.pullConstant_coeff, hxy]

end ComplexGeometry
