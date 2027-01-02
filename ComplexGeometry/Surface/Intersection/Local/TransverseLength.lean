module

import ComplexGeometry.Surface.Intersection.Equation.IdealDifferential
import ComplexGeometry.Surface.Intersection.Equation.PlaneQuotient
public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Manifold.Germ.GermPullback
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential

/-!
# Simple intersections and transverse pairs of sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

namespace holomorphicGerms

theorem finrank_pair_eq_one_iff_injective (e : E ≃L[ℂ] ℂ × ℂ)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
    (hf0 : f x = 0) (hg0 : g x = 0) :
    finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) = 1 ↔
      Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ g x)) := by
  refine ⟨injective_pair_of_finrank_eq_one hf hg hf0 hg0 e,fun hi ↦ ?_⟩
  let p (y : M) := (f y,g y)
  have hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ p x :=
    isLocalDiffeomorphAt_of_injective_pair e hf hg hi
  let a : holomorphicGerms (ℂ × ℂ) (p x) :=
    ofFun (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
  let b : holomorphicGerms (ℂ × ℂ) (p x) :=
    ofFun (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd)
  exact (quotientPairEquiv (pullbackEquiv hp) a b).toLinearEquiv.finrank_eq.symm.trans
    (finrank_plane_axes _ (Prod.ext hf0 hg0))

end holomorphicGerms

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections}

/-- Length one is equivalent to the two differentials spanning the cotangent plane. -/
theorem localIntersection_eq_one_iff (e : E ≃L[ℂ] ℂ × ℂ)
    (hs : s.val x = 0) (ht : t.val x = 0) :
    localIntersection s t x = 1 ↔
      Injective ((sectionDifferential s x).prod (sectionDifferential t x)) :=
  holomorphicGerms.finrank_pair_eq_one_iff_injective e
    (L.mem_sections_iff_at_index.mp s.property x) (K.mem_sections_iff_at_index.mp t.property x)
    ((L.coeff_indexAt _ _).trans hs) ((K.coeff_indexAt _ _).trans ht)

theorem isolatedCommonZeroAt_of_transverse (e : E ≃L[ℂ] ℂ × ℂ)
    (hi : Injective ((sectionDifferential s x).prod (sectionDifferential t x))) :
    IsolatedCommonZeroAt s t x := by
  let p (y : M) := (L.coeff s.val (L.indexAt x) y,K.coeff t.val (K.indexAt x) y)
  have hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ p x :=
    isLocalDiffeomorphAt_of_injective_pair e (L.mem_sections_iff_at_index.mp s.property x)
      (K.mem_sections_iff_at_index.mp t.property x) hi
  by_cases hh : x ∈ commonZeros s t
  · have hz : p x = 0 := Prod.ext ((L.coeff_indexAt _ _).trans hh.1)
      ((K.coeff_indexAt _ _).trans hh.2)
    have hl : hp.localInverse ∘ p =ᶠ[𝓝 x] id := hp.localInverse_eventuallyEq_left
    unfold IsolatedCommonZeroAt
    filter_upwards [hl] with y hy hs ht
    have h0 : p y = 0 := Prod.ext (by simp [p,coeff,hs]) (by simp [p,coeff,ht])
    exact hy.symm.trans ((congrArg hp.localInverse (h0.trans hz.symm)).trans hl.self_of_nhds)
  · unfold IsolatedCommonZeroAt
    filter_upwards [hp.contMDiffAt.continuousAt.eventually_ne
      (show p x ≠ 0 by
        intro h
        exact hh ⟨(L.coeff_indexAt _ _).symm.trans (congrArg Prod.fst h),
          (K.coeff_indexAt _ _).symm.trans (congrArg Prod.snd h)⟩)] with y hy hs ht
    exact (hy (Prod.ext (by simp [p,coeff,hs]) (by simp [p,coeff,ht]))).elim

end LineCocycle

end ComplexGeometry
