module

public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
import ComplexGeometry.Manifold.Germ.GermPullback
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Reduced equations under changes of coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {x : M} {p : M → N}

theorem eventually_iff_of_localDiffeomorphAt
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x) (P : N → Prop) :
    (∀ᶠ y in 𝓝 (p x), P y) ↔ ∀ᶠ z in 𝓝 x, P (p z) := by
  refine ⟨hp.contMDiffAt.continuousAt.eventually,fun h ↦ ?_⟩
  have he : hp.localInverse (p x) = x := hp.localInverse_eventuallyEq_left.self_of_nhds
  have ht : Tendsto hp.localInverse (𝓝 (p x)) (𝓝 x) := by
    simpa only [he] using hp.contMDiffAt_localInverse.continuousAt.tendsto
  filter_upwards [ht.eventually h,hp.localInverse_eventuallyEq_right] with y hy hpy
  exact (congrArg P (show p (hp.localInverse y) = y from hpy)).mp hy

open holomorphicGerms

theorem IsReducedEquationAt.comap {X Y : Type} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} {x : X} {f : Y → ℂ} {S : Set Y}
    (hr : IsReducedEquationAt F S f (p x))
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p x) :
    IsReducedEquationAt E (p ⁻¹' S) (f ∘ p) x := by
  refine ⟨hr.regular.comp x hp.contMDiffAt,?_,hp.contMDiffAt.continuousAt.eventually hr.support,?_⟩
  · exact fun hh ↦ hr.nonzero ((eventually_iff_of_localDiffeomorphAt hp
      (fun y ↦ ¬f y ≠ 0)).mpr hh)
  intro g hg hz
  obtain ⟨u,hu⟩ := (bijective_pullback hp).surjective (ofFun hg)
  obtain ⟨v,hv,rfl⟩ := exists_rep u
  have he := (ofFun_eq_iff (hv.comp _ hp.contMDiffAt) hg).mp hu
  obtain ⟨w,hw,he'⟩ := hr.divides v hv
    ((eventually_iff_of_localDiffeomorphAt hp _).mpr (by
      filter_upwards [hz,he] with z h h' hm
      exact h'.trans (h hm)))
  refine ⟨w ∘ p,hw.comp _ hp.contMDiffAt,he.symm.trans ?_⟩
  exact he'.comp_tendsto hp.contMDiffAt.continuousAt

end ComplexGeometry
