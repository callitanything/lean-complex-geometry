module

import ComplexGeometry.Fibration.LinearSystem.Specialization
public import ComplexGeometry.Curve.Degree.Basic
public import ComplexGeometry.Fibration.LinearSystem.Relation
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import Mathlib.Analysis.CStarAlgebra.Classes
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar

/-!
# Remove a common point from a relation over the base
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module CurveDivisor

universe u

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι ν I : Type*} {κ : Type u} [Fintype I] {L : LineCocycle E X ι} {A : LineCocycle ℂ B κ}
  {s : I → L.sections} (hi : LinearIndependent ℂ s)
  {H : LineCocycle ℂ B ν} {t : ((H.pullback hp).tensor L).sections}
  {w : I → (A.tensor H).sections} {a : A.sections}
  (h : ∀ b, ∀ u : L.sections, DividesSection (fiberDivisorSection hp b) u → u = 0)

include hs hi h in
theorem exists_smaller_relation (he : relationMap hp A s t (w,a) = 0)
    (ha : a ≠ 0) {b : B} (hb : a.val b = 0) :
    ∃ (κ' : Type u) (A' : LineCocycle ℂ B κ') (w' : I → (A'.tensor H).sections) (a' : A'.sections),
      A'.degree = A.degree - 1 ∧ a' ≠ 0 ∧ relationMap hp A' s t (w',a') = 0 := by
  let P := line (point b)
  let u := canonicalSection (point b) (point_nonneg b)
  obtain ⟨a',ha'⟩ := ((isPointSection b).dividesSection_iff a).mpr hb
  have hw (i : I) : DividesSection u (w i) :=
    ((isPointSection b).dividesSection_iff _).mpr
      (coefficients_zero_of_relation hp hs hi h he hb i)
  choose v hv using hw
  let A' := P.homLine A
  let w' (i : I) : (A'.tensor H).sections :=
    ((P.power (-1)).tensorAssoc A H).symm.sectionsEquiv (v i)
  have hw' (i : I) (z : B) : (w i).val z = (w' i).val z * u.val z := by
    rw [← hv i,Hom.mapSections_apply]
    change _ = ((1 : ℂ)⁻¹ * (v i).val z) * u.val z
    simp
  have hav (z : B) : a.val z = a'.val z * u.val z :=
    (congrFun (congrArg Subtype.val ha') z).symm
  refine ⟨_,A',w',a',?_,?_,?_⟩
  · exact (degree_homLine P A).trans (by rw [show P.degree = 1 from (isPointSection b).degree_eq_one])
  · intro hz
    apply ha
    apply Subtype.ext
    funext z
    rw [hav,hz]
    exact zero_mul _
  · obtain ⟨z,hz⟩ := exists_ne b
    obtain ⟨x,rfl⟩ := hs z
    apply (((A'.tensor H).pullback hp).tensor L).eq_of_dense
      (dense_fiberDivisorSection hp b ⟨x,hz⟩)
    intro y hy
    have hu : u.val (p y) ≠ 0 := hy
    have he' := (relationMap_eq_zero_iff hp A s t w a).mp he y
    simp_rw [hw',hav,mul_right_comm _ (u.val (p y)), ← Finset.sum_mul] at he'
    have he'' := mul_right_cancel₀ hu he'
    simp only [relationMap,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sub,Pi.sub_apply,
      Submodule.coe_sum,Finset.sum_apply,tensorSections_apply,pullbackSections_apply,
      Iso.sectionsEquiv_apply,Iso.symm_hom_apply]
    change _ - (1 : ℂ)⁻¹ * (a'.val (p y) * t.val y) = (0 : ℂ)
    rw [inv_one,one_mul,sub_eq_zero]
    exact he''

end ComplexGeometry.LineCocycle
