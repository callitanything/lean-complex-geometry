module

import ComplexGeometry.Surface.Resolution.Multiplicity.MultiplicityBound
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.Surface.Intersection.Local.IntersectionPullback
import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import ComplexGeometry.Surface.Intersection.Local.RepeatedIntersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Proper intersections in a point blow-up
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle Module
open scoped RiemannSphere

namespace PointBlowup

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} (ha : L.multiplicityAt s a ≠ ⊤)
  (hb : K.multiplicityAt t a ≠ ⊤)

theorem finite_preimage_strictTransform {S : Set X} (h : S.Finite) :
    (blowdown e a ⁻¹' S ∩ {p | (strictTransform e a s ha).val p = 0}).Finite := by
  apply ((finite_exceptional_intersection e a s ha).union (h.image (lift e a))).subset
  rintro p ⟨hp,hz⟩
  by_cases he : blowdown e a p = a
  · exact Or.inl ⟨by rw [range_exceptional]; exact he,hz⟩
  exact Or.inr ⟨blowdown e a p,hp,PointReplacement.lift_base he⟩

theorem finite_commonZeros_strict_total (hf : (commonZeros s t).Finite) :
    (commonZeros (strictTransform e a s ha) (totalTransform e a t)).Finite := by
  apply (finite_preimage_strictTransform e a ha hf).subset
  rintro p ⟨hs,ht⟩
  refine ⟨⟨?_,ht⟩,hs⟩
  rw [← strictTransform_mul e a s ha p,hs,zero_mul]

theorem finite_commonZeros_strict_strict (hf : (commonZeros s t).Finite) :
    (commonZeros (strictTransform e a s ha) (strictTransform e a t hb)).Finite := by
  apply (finite_commonZeros_strict_total e a ha hf).subset
  rintro p ⟨hs,ht⟩
  refine ⟨hs,?_⟩
  change t.val (blowdown e a p) = 0
  rw [← strictTransform_mul e a t hb p,ht,zero_mul]

theorem sectionGerm_totalTransform (p : PointBlowup e a) :
    sectionGerm (totalTransform e a s) p = sectionGerm (strictTransform e a s ha) p *
      sectionGerm (exceptionalSection e a) p ^ (L.multiplicityAt s a).toNat := by
  let q := (exceptionalLine e a).powSection (exceptionalSection e a) (L.multiplicityAt s a).toNat
  have he : Hom.mapSections (strictTransform e a s ha) q = totalTransform e a s :=
    (exists_quotient e a s ha).choose_spec.1
  rw [← he,sectionGerm_mapSections,sectionGerm_powSection,mul_comm]

theorem localIntersection_total_eq_strict {ν : Type*}
    {A : LineCocycle E (PointBlowup e a) ν} (u : A.sections)
    {p : PointBlowup e a} (hp : blowdown e a p ≠ a) :
    localIntersection u (totalTransform e a s) p =
      localIntersection u (strictTransform e a s ha) p := by
  refine localIntersection_eq_of_unit u ⟨_,?_,sectionGerm_totalTransform e a ha p⟩
  apply IsUnit.pow
  rw [holomorphicGerms.isUnit_iff,value_sectionGerm,ne_eq,exceptionalSection_zero_iff]
  exact hp

theorem localIntersection_strict_total {p : PointBlowup e a} (hp : blowdown e a p ≠ a) :
    localIntersection (strictTransform e a s ha) (totalTransform e a t) p =
      localIntersection s t (blowdown e a p) := by
  rw [localIntersection_comm,← localIntersection_total_eq_strict e a ha _ hp,
    localIntersection_comm]
  exact localIntersection_pullback s t (contMDiff_blowdown e a) (isLocalDiffeomorphAt_blowdown e a hp)

theorem localIntersection_strict_strict {p : PointBlowup e a} (hp : blowdown e a p ≠ a) :
    localIntersection (strictTransform e a s ha) (strictTransform e a t hb) p =
      localIntersection s t (blowdown e a p) := by
  rw [← localIntersection_total_eq_strict e a hb _ hp,localIntersection_strict_total e a ha hp]

end PointBlowup

end ComplexGeometry
