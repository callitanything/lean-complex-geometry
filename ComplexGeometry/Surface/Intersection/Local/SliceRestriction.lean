module

public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.LineBundle.Stalk.LineStalk
public import ComplexGeometry.Manifold.Germ.GermPullback
import ComplexGeometry.LineBundle.Section.OnSubset.RestrictionGerm

/-!
# Restriction of surface germs along a local parametrization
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

include hγ hz hi in
omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem surjective_germ_of_slice :
    Surjective (holomorphicGerms.pullback hγ) := by
  intro u
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  have h₀ : z (γ 0) = 0 := hi.eq_of_nhds
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f ∘ z) (γ 0) :=
    (show ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f (z (γ 0)) by rw [h₀]; exact hf).comp _ hz
  refine ⟨ofFun hc,?_⟩
  rw [pullback_ofFun,ofFun_eq_iff]
  filter_upwards [hi] with r hr
  exact congrArg f hr

include hs hγ hz hp hq hi in
theorem germ_slice_eq_zero_iff (u : holomorphicGerms E (γ 0)) :
    holomorphicGerms.pullback hγ u = 0 ↔ sectionGerm s (γ 0) ∣ u := by
  have h₀ : z (γ 0) = 0 := hi.eq_of_nhds
  have h : holomorphicGerms.pullback hγ (sectionGerm s (γ 0)) = 0 := by
    rw [sectionGerm,pullback_ofFun]
    apply (ofFun_eq_iff _ (contMDiffAt_const (c := (0 : ℂ)))).mpr
    filter_upwards [hp,hγ.continuousAt.eventually
      ((L.domain _).isOpen.mem_nhds (L.mem_domain (γ 0)))] with r hr hr'
    exact (L.coeff_eq_zero_iff s.val hr').mpr hr
  refine ⟨?_,fun h' ↦ by obtain ⟨v,rfl⟩ := h'; rw [map_mul,h,zero_mul]⟩
  obtain ⟨f,hf,rfl⟩ := exists_rep u
  intro hh
  rw [pullback_ofFun] at hh
  have ht : ∀ᶠ r in 𝓝 (z (γ 0)), f (γ r) = 0 := by
    rw [h₀]
    exact (ofFun_eq_iff (hf.comp 0 hγ) (contMDiffAt_const (c := (0 : ℂ)))).mp hh
  obtain ⟨g,hg,hfg⟩ := (hs.equation (L.mem_domain (γ 0))).divides hf (by
    filter_upwards [hq,hz.continuousAt.eventually ht] with y hy hy' hS
    rwa [hy ((hs.zero_iff _).mpr hS)] at hy')
  refine ⟨ofFun hg,?_⟩
  rw [mul_comm]
  exact (ofFun_eq_iff hf (hg.mul (L.mem_sections_iff_at_index.mp s.property (γ 0)))).mpr hfg

end ComplexGeometry.LineCocycle
