module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Inverting a compact perturbation of the identity modulo constants
-/

public section

namespace ComplexGeometry

theorem exists_sub_compact_constant {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (x₀ : T) (K : C(T, ℂ) →L[ℂ] C(T, ℂ)) (hk : IsCompactOperator K)
    (hfix : ∀ u : C(T, ℂ), ∀ c : ℂ, (∀ x, u x - K u x = c) → ∀ x, u x = u x₀)
    (f : C(T, ℂ)) :
    ∃ (u : C(T, ℂ)) (c : ℂ), ∀ x, f x = u x - K u x + c := by
  let P : C(T, ℂ) →L[ℂ] C(T, ℂ) :=
    1 - (ContinuousLinearMap.const ℂ T).comp (ContinuousMap.evalCLM ℂ x₀)
  let S : C(T, ℂ) →L[ℂ] C(T, ℂ) := P.comp K
  have hS : IsCompactOperator S := hk.clm_comp P
  have hSeval (u : C(T, ℂ)) (x : T) : S u x = K u x - K u x₀ := by
    simp [S, P]
  have hno : ¬ Module.End.HasEigenvalue (S : Module.End ℂ C(T, ℂ)) 1 := by
    intro he
    obtain ⟨u, hu⟩ := he.exists_hasEigenvector
    obtain ⟨hu, hune⟩ := Module.End.hasEigenvector_iff.mp hu
    have hu' : S u = u := by
      simpa using (Module.End.mem_eigenspace_iff.mp hu)
    have hzero : u x₀ = 0 := by
      have hh := congrArg (fun v : C(T, ℂ) => v x₀) hu'
      simpa [hSeval] using hh.symm
    have hconst : ∀ x, u x - K u x = - K u x₀ := by
      intro x
      have hh := congrArg (fun v : C(T, ℂ) => v x) hu'
      rw [hSeval] at hh
      linear_combination hh.symm
    have hz : u = 0 := by
      ext x
      have hh := hfix u (- K u x₀) hconst x
      simpa [hzero] using hh
    exact hune hz
  have hres := (hS.hasEigenvalue_or_mem_resolventSet (μ := 1) one_ne_zero).resolve_left hno
  have hbij : Function.Bijective (1 - S : C(T, ℂ) →L[ℂ] C(T, ℂ)) := by
    rw [spectrum.mem_resolventSet_iff] at hres
    rw [ContinuousLinearMap.isUnit_iff_bijective] at hres
    simpa using hres
  obtain ⟨u, hu⟩ := hbij.surjective f
  refine ⟨u, K u x₀, ?_⟩
  intro x
  have hh := congrArg (fun v : C(T, ℂ) => v x) hu
  simp [hSeval] at hh
  linear_combination hh.symm

end ComplexGeometry
