module

import ComplexGeometry.Surface.Intersection.Local.SliceRestriction
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Algebra.LocalRing.QuotientRestriction
import ComplexGeometry.Curve.Germ.CurveGermLength

/-!
# The local intersection number in a single complex parameter
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module holomorphicGerms

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {S : Set M}
  {γ : ℂ → M} {z : M → ℂ}
variable (hγ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ γ 0)
  (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z (γ 0))
  (hi : z ∘ γ =ᶠ[𝓝 0] id)
  (hs : IsDefiningSection s S)
  (hp : ∀ᶠ r in 𝓝 (0 : ℂ), s.val (γ r) = 0)
  (hq : ∀ᶠ y in 𝓝 (γ 0), s.val y = 0 → γ (z y) = y)

include hγ hz hi hs hp hq in
theorem analyticOrderAt_slice
    (h : IsolatedCommonZeroAt s t (γ 0)) :
    analyticOrderAt (K.coeff t.val (K.indexAt (γ 0)) ∘ γ) 0 =
      (localIntersection s t (γ 0) : ℕ∞) := by
  let g := (K.coeff t.val (K.indexAt (γ 0)) ∘ γ)
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g 0 :=
    (K.mem_sections_iff_at_index.mp t.property (γ 0)).comp 0 hγ
  have hn : curveOrderAt g 0 ≠ ⊤ := by
    intro ht
    have h₀ : z (γ 0) = 0 := hi.eq_of_nhds
    have hh : ∀ᶠ r in 𝓝 (0 : ℂ), r = 0 := by
      filter_upwards [hi,hp,hγ.continuousAt.eventually h,
        hγ.continuousAt.eventually ((K.domain _).isOpen.mem_nhds (K.mem_domain (γ 0))),
        curveOrderAt_eq_top.mp ht] with r hr hs' h' hr' hr''
      exact (show z (γ r) = r from hr).symm.trans
        ((congrArg z (h' hs' ((K.coeff_eq_zero_iff t.val hr').mp hr''))).trans h₀)
    obtain ⟨r,hr,hz⟩ := ((eventually_mem_nhdsWithin :
      ∀ᶠ r in 𝓝[≠] (0 : ℂ), r ∈ ({0} : Set ℂ)ᶜ).and
      (hh.filter_mono nhdsWithin_le_nhds)).exists
    exact hr hz
  let i : IntersectionAlgebra s t (γ 0) ≃ₐ[ℂ]
      ↥(holomorphicGerms ℂ (0 : ℂ)) ⧸ Ideal.span {ofFun hg} :=
    quotientRestriction (surjective_germ_of_slice hγ hz hi)
      (germ_slice_eq_zero_iff hγ hz hi hs hp hq) (sectionGerm t (γ 0))
  have hj : localIntersection s t (γ 0) = (curveOrderAt g 0).toNat :=
    i.toLinearEquiv.finrank_eq.trans (finrank_quotient_ofFun hg hn)
  rw [hj,ENat.natCast_toNat hn]
  rfl

end ComplexGeometry.LineCocycle
