module

public import ComplexGeometry.Manifold.Germ.HolomorphicGerms
public import ComplexGeometry.Manifold.Chart.ChartFunctions
public import SeveralComplexVariables.AnalyticGerm.RelativePrimality
import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Holomorphic local rings in arbitrary complex coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open SeveralComplexVariables

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace holomorphicGerms

/-- Express a germ in any chart containing its center. -/
def inChart (ha : x ∈ (chartAt E a).source) :
    holomorphicGerms E x →ₐ[ℂ] AnalyticGerm ℂ (chartAt E a x) where
  toFun u := ⟨u.val.compTendsto (chartAt E a).symm (by
    have h := (chartAt E a).continuousAt_symm ((chartAt E a).map_source ha)
    simpa only [(chartAt E a).left_inv ha] using h.tendsto), by
      obtain ⟨f, hf, rfl⟩ := exists_rep u
      exact ⟨_, (analyticAt_symm_chart_iff a ha).mpr hf, rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' u v := by
    obtain ⟨f, hf, rfl⟩ := exists_rep u
    obtain ⟨g, hg, rfl⟩ := exists_rep v
    rfl
  map_mul' u v := by
    obtain ⟨f, hf, rfl⟩ := exists_rep u
    obtain ⟨g, hg, rfl⟩ := exists_rep v
    rfl
  commutes' _ := rfl

theorem inChart_ofFun (ha : x ∈ (chartAt E a).source)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) :
    inChart ha (ofFun hf) = AnalyticGerm.ofAnalyticAt (f ∘ (chartAt E a).symm)
      ((analyticAt_symm_chart_iff a ha).mpr hf) := rfl

theorem bijective_inChart (ha : x ∈ (chartAt E a).source) : Bijective (inChart ha) := by
  let e := chartAt E a
  constructor
  · intro u v he
    obtain ⟨f, hf, rfl⟩ := exists_rep u
    obtain ⟨g, hg, rfl⟩ := exists_rep v
    rw [inChart_ofFun, inChart_ofFun, AnalyticGerm.ofAnalyticAt_eq_iff] at he
    apply (ofFun_eq_iff _ _).mpr
    filter_upwards [(e.continuousAt ha).tendsto.eventually he,
      e.open_source.mem_nhds ha] with y hy hys
    change f (e.symm (e y)) = g (e.symm (e y)) at hy
    rwa [e.left_inv hys] at hy
  · intro u
    obtain ⟨g, hg, rfl⟩ := AnalyticGerm.exists_rep u
    have he : g ∘ e ∘ e.symm =ᶠ[𝓝 (e x)] g :=
      by
        filter_upwards [e.open_target.mem_nhds (e.map_source ha)] with z hz
        exact congrArg g (e.right_inv hz)
    have hge : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g ∘ e) x :=
      (analyticAt_symm_chart_iff a ha).mp (hg.congr he.symm)
    refine ⟨ofFun hge, ?_⟩
    rw [inChart_ofFun, AnalyticGerm.ofAnalyticAt_eq_iff]
    exact he

/-- The chart equivalence transports factoriality, independently of any
choice of normalization for irreducible germs. -/
def chartEquiv (ha : x ∈ (chartAt E a).source) :
    holomorphicGerms E x ≃ₐ[ℂ] AnalyticGerm ℂ (chartAt E a x) :=
  AlgEquiv.ofBijective _ (bijective_inChart ha)

instance instIsDomain : IsDomain (holomorphicGerms E x) :=
  Injective.isDomain _ (bijective_inChart (mem_chart_source E x)).injective

instance instUniqueFactorizationMonoid :
    UniqueFactorizationMonoid (holomorphicGerms E x) :=
  (chartEquiv (mem_chart_source E x)).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance

end holomorphicGerms

end ComplexGeometry
