module

public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
import ComplexGeometry.AnalyticSet.Component.ComponentRegularLocus
import ComplexGeometry.Curve.Germ.CurveOrder
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
import ComplexGeometry.AnalyticSet.Equation.ReducedSimpleEquation

/-!
# Orders along transverse arcs are independent of the reduced equation
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {d : ℂ → M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem LocallyAssociatedAt.analyticOrderAt_comp (h : LocallyAssociatedAt E f g (d 0))
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (d 0))
    (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0) :
    analyticOrderAt (f ∘ d) 0 = analyticOrderAt (g ∘ d) 0 := by
  obtain ⟨u, hu, hne, he⟩ := h
  have hu' := hu.comp 0 hd
  have hf' := hf.comp 0 hd
  have he' : (g ∘ d) =ᶠ[𝓝 (0 : ℂ)] (fun z ↦ (u ∘ d) z * (f ∘ d) z) :=
    hd.continuousAt.eventually he
  have hh := curveOrderAt_congr he'
  rw [curveOrderAt_mul hu' hf', (curveOrderAt_eq_zero hu').mpr (by simpa using hne), zero_add] at hh
  simpa only [curveOrderAt_model] using hh.symm

theorem IsReducedEquationAt.transverse_iff (h : IsReducedEquationAt E Z f (d 0))
    (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0) :
    IsTransverseArc E Z d ↔ analyticOrderAt (f ∘ d) 0 = 1 := by
  constructor
  · rintro ⟨_, g, hg, he, ho⟩
    have hg0 : g (d 0) = 0 := by
      by_contra hne
      have hz : analyticOrderAt (g ∘ d) 0 = 0 := analyticOrderAt_eq_zero.mpr (.inr hne)
      rw [ho] at hz
      exact one_ne_zero hz
    have hg' : IsReducedEquationAt E Z g (d 0) :=
      IsReducedEquationAt.of_transverse_arc hg hg0 he rfl hd ho
    exact ((h.associated hg').analyticOrderAt_comp h.regular hd).trans ho
  · intro ho
    exact ⟨hd, f, h.regular, h.support, ho⟩

theorem IsAnalyticHypersurface.transverse_iff_of_mem_component {S : Set M}
    (h : IsAnalyticHypersurface E Z) (hs : S ∈ analyticComponents E Z) (hx : d 0 ∈ S) :
    IsTransverseArc E Z d ↔
      IsTransverseArc E S d ∧ ∀ T ∈ analyticComponents E Z, T ≠ S → d 0 ∉ T := by
  constructor
  · intro hz
    have hreg : d 0 ∈ hypersurfaceRegularLocus E Z := hz.mem_regularLocus
    have hu : ∀ T ∈ analyticComponents E Z, T ≠ S → d 0 ∉ T := by
      intro T ht hne hxT
      exact hne (h.eq_component_of_regular ht hs hreg hxT hx)
    exact ⟨hz.congr (h.eventually_eq_of_unique_component hs hu), hu⟩
  · rintro ⟨hz, hu⟩
    apply hz.congr
    filter_upwards [h.eventually_eq_of_unique_component hs hu] with y hy
    exact hy.symm

end ComplexGeometry
