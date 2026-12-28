module

public import ComplexGeometry.AnalyticSet.Equation.ReducedSimpleEquation

/-!
# Transverse holomorphic arcs defined from the support alone
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- A germ of holomorphic arc at zero transverse to a hypersurface. -/
def IsTransverseArc (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) (d : ℂ → M) : Prop :=
  ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ d 0 ∧
    ∃ f : M → ℂ, ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (d 0) ∧
      (∀ᶠ y in 𝓝 (d 0), y ∈ Z ↔ f y = 0) ∧ analyticOrderAt (f ∘ d) 0 = 1

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {T : Set M} {d : ℂ → M}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem IsTransverseArc.congr (h : IsTransverseArc E Z d)
    (hs : ∀ᶠ y in 𝓝 (d 0), y ∈ Z ↔ y ∈ T) : IsTransverseArc E T d := by
  obtain ⟨hd, f, hf, hfZ, ho⟩ := h
  refine ⟨hd, f, hf, ?_, ho⟩
  filter_upwards [hs, hfZ] with y hy hz
  exact hy.symm.trans hz

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem IsTransverseArc.mem_regularLocus (h : IsTransverseArc E Z d) :
    d 0 ∈ hypersurfaceRegularLocus E Z := by
  obtain ⟨hd, f, hf, hs, ho⟩ := h
  have hzero : f (d 0) = 0 := by
    have hn : analyticOrderAt (f ∘ d) 0 ≠ 0 := by rw [ho]; exact one_ne_zero
    exact (analyticOrderAt_ne_zero.mp hn).2
  exact ⟨hs.self_of_nhds.mpr hzero, f, hf, hs, d, rfl, hd, ho⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem mem_regularLocus_iff_exists_transverseArc :
    x ∈ hypersurfaceRegularLocus E Z ↔ ∃ d, d 0 = x ∧ IsTransverseArc E Z d := by
  constructor
  · rintro ⟨hxZ, f, hf, hs, d, hd, hda, ho⟩
    refine ⟨d, hd, hda, f, ?_, ?_, ho⟩
    · simpa only [hd] using hf
    · simpa only [hd] using hs
  · rintro ⟨d, rfl, hd⟩
    exact hd.mem_regularLocus

end ComplexGeometry
