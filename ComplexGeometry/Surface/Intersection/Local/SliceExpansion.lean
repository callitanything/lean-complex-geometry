module

import ComplexGeometry.Surface.Intersection.Local.SliceOrder
import ComplexGeometry.Surface.Intersection.Local.CentralSlice
import ComplexGeometry.Manifold.Germ.RegularGerm
public import ComplexGeometry.Divisor.DefiningSection.Basic
public import ComplexGeometry.Surface.Intersection.Length.IntersectionSequence
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential

/-!
# An expansion with the local intersection number as order on the central slice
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
  {x : M} {z w : M → ℂ}

theorem exists_slice_expansion (e : E ≃L[ℂ] ℂ × ℂ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x) (hz₀ : z x = 0)
    (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hw₀ : w x = 0)
    (hi : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)))
    (he : ∀ᶠ y in 𝓝 x, w y = 0 ↔ s.val y = 0)
    (hs : IsDefiningSection s S) (ht : t.val x = 0) (h : IsolatedCommonZeroAt s t x) :
    ∃ (g : ℂ → ℂ) (A : M → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      analyticOrderAt g 0 = (localIntersection s t x : ℕ∞) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x ∧
      ∀ᶠ y in 𝓝 x, K.coeff t.val (K.indexAt x) y = g (z y) + A y * w y := by
  have hq := isLocalDiffeomorphAt_of_injective_pair e hz hw hi
  have hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) w x) := by
    intro c
    obtain ⟨v,hv⟩ := (hq.mfderivToContinuousLinearEquiv (by simp)).surjective (0,c)
    exact ⟨v,(modelDifferential_linear_comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
      hq.contMDiffAt v).trans (congrArg Prod.snd hv)⟩
  obtain ⟨γ,hγ,rfl,hj,h₁,h₂⟩ := exists_central_slice hq hz₀ hw₀
  have hp : ∀ᶠ r in 𝓝 (0 : ℂ), s.val (γ r) = 0 := by
    filter_upwards [hγ.continuousAt.eventually he,h₁] with r hr hr'
    exact hr.mp hr'
  have hq' : ∀ᶠ y in 𝓝 (γ 0), s.val y = 0 → γ (z y) = y := by
    filter_upwards [h₂,he] with y hy hy' hys
    exact hy (hy'.mpr hys)
  let g := (K.coeff t.val (K.indexAt (γ 0)) ∘ γ)
  have ha := K.mem_sections_iff_at_index.mp t.property (γ 0)
  have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g 0 := ha.comp _ hγ
  have hgz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ z) (γ 0) :=
    (show ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (z (γ 0)) by rw [hz₀]; exact hg).comp _ hz
  obtain ⟨A,hA,hf⟩ := exists_factor_of_regular_germ e.toLinearEquiv hw hw₀ hd (ha.sub hgz)
    (by
      filter_upwards [h₂] with y hy hw'
      change K.coeff t.val _ y - K.coeff t.val _ (γ (z y)) = 0
      rw [hy hw',sub_self])
  refine ⟨g,A,(analyticAt_symm_curveChart_iff 0 (mem_chart_source ℂ 0)).mpr hg,
    (K.coeff_indexAt _ _).trans ht,analyticOrderAt_slice hγ hz hj hs hp hq' h,hA,?_⟩
  filter_upwards [hf] with y hy
  exact (sub_eq_iff_eq_add'.mp hy)

end ComplexGeometry.LineCocycle
