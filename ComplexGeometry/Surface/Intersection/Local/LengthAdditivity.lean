module

import ComplexGeometry.Algebra.LocalRing.PairLength
import ComplexGeometry.Surface.Intersection.Local.IsolatedLength
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Surface.Intersection.Local.IntersectionStalk

/-!
# Local intersection multiplicities of sums of effective divisors
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

namespace LineCocycle

variable {E ι κ ν ρ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {x : M}
  {A : LineCocycle E M ν} {B : LineCocycle E M ρ} {u : A.sections} {w : B.sections}

theorem sectionGerm_tensorSections (s : L.sections) (t : K.sections) (x : M) :
    sectionGerm (L.tensorSections K s t) x = sectionGerm s x * sectionGerm t x := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (L.tensor_coeff_mul K s.val t.val (L.indexAt x) (K.indexAt x))

theorem sectionGerm_mapSections (a : L.Hom K) (s : L.sections) (x : M) :
    sectionGerm (a.mapSections s) x = sectionGerm s x * sectionGerm a x := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [(L.domain (L.indexAt x)).isOpen.mem_nhds (L.mem_domain x)] with y hy
  change K.coeff (a.mapSections s).val (K.indexAt x) y =
    L.coeff s.val (L.indexAt x) y * (L.homLine K).coeff a.val (L.indexAt x,K.indexAt x) y
  have hn := L.factor_ne_zero (L.mem_domain y) hy
  rw [homLine_coeff,coeff,coeff,coeff,Hom.mapSections_apply]
  field_simp

theorem IsolatedCommonZeroAt.symm (h : IsolatedCommonZeroAt s t x) :
    IsolatedCommonZeroAt t s x :=
  h.mono fun _ hy ht hs ↦ hy hs ht

theorem IsolatedCommonZeroAt.tensor_right (ht : IsolatedCommonZeroAt s t x)
    (hu : IsolatedCommonZeroAt s u x) : IsolatedCommonZeroAt s (K.tensorSections A t u) x := by
  unfold IsolatedCommonZeroAt at *
  filter_upwards [ht,hu] with y hyt hyu hs he
  rw [tensorSections_apply,mul_eq_zero] at he
  exact he.elim (hyt hs) (hyu hs)

theorem localIntersection_eq_of_unit (s : L.sections)
    (h : ∃ v : holomorphicGerms E x, IsUnit v ∧ sectionGerm w x = sectionGerm t x * v) :
    localIntersection s w x = localIntersection s t x := by
  obtain ⟨v,hv,he⟩ := h
  have hi : intersectionIdeal s w x = intersectionIdeal s t x := by
    rw [intersectionIdeal,intersectionIdeal,he,Ideal.span_insert,Ideal.span_insert,
      Ideal.span_singleton_mul_right_unit hv]
  exact (Ideal.quotientEquivAlgOfEq ℂ hi).toLinearEquiv.finrank_eq

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T1Space M]

theorem localIntersection_of_sectionGerm_mul (d : 2 ≤ finrank ℂ E)
    (hw : IsolatedCommonZeroAt s w x) (hu : IsolatedCommonZeroAt s u x)
    (he : sectionGerm w x = sectionGerm t x * sectionGerm u x) :
    localIntersection s w x = localIntersection s t x + localIntersection s u x := by
  have hf := hw.finiteDimensional
  unfold localIntersection IntersectionAlgebra intersectionIdeal at *
  rw [he] at hf ⊢
  exact holomorphicGerms.finrank_quotient_pair_mul _ _ _ ℂ (fun _ ↦ hu.dvd_of_dvd_mul d)

theorem localIntersection_tensor_right (d : 2 ≤ finrank ℂ E)
    (ht : IsolatedCommonZeroAt s t x) (hu : IsolatedCommonZeroAt s u x) :
    localIntersection s (K.tensorSections A t u) x =
      localIntersection s t x + localIntersection s u x :=
  localIntersection_of_sectionGerm_mul d (ht.tensor_right hu) hu (sectionGerm_tensorSections t u x)

theorem localIntersection_tensor_left (d : 2 ≤ finrank ℂ E)
    (ht : IsolatedCommonZeroAt s u x) (hu : IsolatedCommonZeroAt t u x) :
    localIntersection (L.tensorSections K s t) u x =
      localIntersection s u x + localIntersection t u x := by
  rw [localIntersection_comm,localIntersection_tensor_right d ht.symm hu.symm,
    localIntersection_comm u s,localIntersection_comm u t]

end LineCocycle

end ComplexGeometry
