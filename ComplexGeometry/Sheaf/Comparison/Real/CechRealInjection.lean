module

import ComplexGeometry.Sheaf.Period.Primitive.PrimitiveEvaluation
import ComplexGeometry.Sheaf.Period.Exponential.LocallyConstantPrimitive
import ComplexGeometry.Algebra.GroupAction.TranslationRetraction
public import ComplexGeometry.Sheaf.Function.ComplexValues
import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstCechRepresentative

/-!
# Real and integral cohomology detected by local holomorphic functions
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison

namespace ComplexGeometry

variable {X : TopCat.{0}} {F : AbSheaf X}
  {G : Type} [AddCommGroup G] {ι : Type} {U : ι → Opens X}
  {L : ComplexValues F} {φ : GX X G ⟶ F} {k : G →+ ℂ}
  {z : A (GX X G) U 1} {u : A F U 0}

variable [CompactSpace X] [PreconnectedSpace X]

theorem ComplexValues.Extends.exists_primitive (h : L.Extends φ k)
    (hinj : Function.Injective k) (hk : ∀ g, (k g).im = 0)
    (hc : ∀ x : X, ∃ i, x ∈ U i)
    (e : d F U 0 u = cm U φ 1 z) :
    ∃ v : A (GX X G) U 0, d (GX X G) U 0 v = z := by
  obtain ⟨r, _, hr⟩ := exists_translation_retraction k hinj
  apply exists_primitive_of_locallyConstant (fun i ↦ r ∘ L.primitive u i)
    (fun i ↦ (h.isLocallyConstant_primitive hk hc e i).comp r)
  intro V i j hi hj x
  exact hr _ _ _ (h.primitive_sub e V i j hi hj x)

/-- In degree one no class from the real coefficient subgroup is lost. -/
theorem ComplexValues.Extends.injective_H_one (h : L.Extends φ k)
    (hinj : Function.Injective k) (hk : ∀ g, (k g).im = 0) :
    Function.Injective (Sheaf.H.map φ 1) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  obtain ⟨U, hU, hu, z, hz, rfl⟩ := exists_centered_cech_one (GX X G) y
  have hclosed : d F U 1 (cm U φ 1 z) = 0 := by rw [d_cm, hz, map_zero]
  have hzero : kappa F 1 hu (cl (cm U φ 1 z) hclosed) = 0 := by
    rw [← cl_cm, kappa_natural]
    exact hy
  have hz' : cl (cm U φ 1 z) hclosed = 0 := by
    apply (degree_one_inj F hu)
    simpa only [map_zero] using hzero
  obtain ⟨u, he⟩ := (cl_zero_iff _ _).mp hz'
  have hc : ∀ x : X, ∃ i, x ∈ U i := fun x ↦ ⟨x, hU x⟩
  have hz'' : cl z hz = 0 := (cl_zero_iff z hz).mpr (h.exists_primitive hinj hk hc he)
  rw [hz'', map_zero]

end ComplexGeometry
