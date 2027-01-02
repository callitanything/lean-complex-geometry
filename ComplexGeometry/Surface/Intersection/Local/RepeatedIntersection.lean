module

import ComplexGeometry.Surface.Intersection.Local.LengthAdditivity
import ComplexGeometry.Surface.Intersection.Local.TransverseLength
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.LineBundle.Section.Identity

/-!
# Repeated components and the finiteness of transverse intersections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {x : M}

theorem sectionGerm_powSection (s : L.sections) (x : M) (n : ℕ) :
    sectionGerm (L.powSection s n) x = sectionGerm s x ^ n := by
  apply Subtype.ext
  change (↑((L.power n).coeff (L.powSection s n).val (L.indexAt x)) : Germ (𝓝 x) ℂ) =
    (↑(L.coeff s.val (L.indexAt x)) : Germ (𝓝 x) ℂ) ^ n
  rw [← Germ.coe_pow]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun y ↦ by simp [coeff,power,mul_pow])

theorem IsolatedCommonZeroAt.pow_right (h : IsolatedCommonZeroAt s t x) (n : ℕ) :
    IsolatedCommonZeroAt s (K.powSection t n) x := by
  unfold IsolatedCommonZeroAt at *
  filter_upwards [h] with y hy hs ht
  rw [powSection_apply] at ht
  exact hy hs (eq_zero_of_pow_eq_zero ht)

theorem isClosed_commonZeros (s : L.sections) (t : K.sections) :
    IsClosed (commonZeros s t) :=
  (isClosed_equal s 0).inter (isClosed_equal t 0)

theorem finite_commonZeros_of_isolated [CompactSpace M]
    (h : ∀ x ∈ commonZeros s t, IsolatedCommonZeroAt s t x) :
    (commonZeros s t).Finite := by
  apply (isClosed_commonZeros s t).isCompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (h x hx)
  refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hu,hx⟩)⟩
  exact fun y hy ↦ hU hy.1 hy.2.1 hy.2.2

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem finite_commonZeros_of_transverse [CompactSpace M] (e : E ≃L[ℂ] ℂ × ℂ)
    (h : ∀ x ∈ commonZeros s t, Injective ((sectionDifferential s x).prod (sectionDifferential t x))) :
    (commonZeros s t).Finite :=
  finite_commonZeros_of_isolated fun x hx ↦ isolatedCommonZeroAt_of_transverse e (h x hx)

variable [T1Space M]

theorem localIntersection_pow_right (d : 2 ≤ finrank ℂ E)
    (h : IsolatedCommonZeroAt s t x) (n : ℕ) :
    localIntersection s (K.powSection t n) x = n * localIntersection s t x := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact localIntersection_eq_zero _ _ _ (fun he ↦ by simpa using he.2)
  | succ n ih =>
    have he : sectionGerm (K.powSection t (n+1)) x =
        sectionGerm (K.powSection t n) x * sectionGerm t x := by
      rw [sectionGerm_powSection,sectionGerm_powSection,pow_succ]
    rw [localIntersection_of_sectionGerm_mul d (h.pow_right (n+1)) h he,ih,add_mul,one_mul]

theorem localIntersection_pow (d : 2 ≤ finrank ℂ E)
    (h : IsolatedCommonZeroAt s t x) (m n : ℕ) :
    localIntersection (L.powSection s m) (K.powSection t n) x =
      m * n * localIntersection s t x := by
  rw [localIntersection_comm,localIntersection_pow_right d (h.pow_right n).symm,
    localIntersection_comm,localIntersection_pow_right d h,mul_assoc]

end LineCocycle

end ComplexGeometry
