module

public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.AnalyticSet.Hypersurface.LocalAssociation
import ComplexGeometry.Manifold.Germ.AnalyticChart

/-!
# The line and distinguished section of an effective Cartier divisor

Equations are required to agree up to a holomorphic unit on each
overlap. Nonvanishing arbitrarily close to each point makes the value
of this unit unique, even at a common zero of the equations.
-/

@[expose] public noncomputable section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

/-- Local equations for an effective Cartier divisor on a complex manifold. -/
structure CartierEquations (E M ι : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  domain : ι → Opens M
  indexAt : M → ι
  mem_domain : ∀ x, x ∈ domain (indexAt x)
  equation : ι → M → ℂ
  regular : ∀ i x, x ∈ domain i → ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (equation i) x
  nonzero : ∀ i x, x ∈ domain i → ∃ᶠ y in 𝓝 x, equation i y ≠ 0
  agree : ∀ i j x, x ∈ domain i → x ∈ domain j →
    LocallyAssociatedAt E (equation i) (equation j) x

namespace CartierEquations

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] (D : CartierEquations E M ι)
  {i j k : ι} {x : M}

/-- The transition multiplier, extended by one outside the overlap. -/
def factor (i j : ι) (x : M) : ℂ := by
  classical
  exact if h : x ∈ D.domain i ∧ x ∈ D.domain j then
    (D.agree i j x h.1 h.2).choose x else 1

theorem factor_eq (hi : x ∈ D.domain i) (hj : x ∈ D.domain j)
    {u : M → ℂ} (hu : ContinuousAt u x)
    (he : ∀ᶠ y in 𝓝 x, D.equation j y = u y * D.equation i y) :
    D.factor i j x = u x := by
  let h := D.agree i j x hi hj
  have hu' := h.choose_spec.1.continuousAt
  have he' := h.choose_spec.2.2
  have hval := LocallyAssociatedAt.unique_value (D.nonzero i x hi) hu' hu he' he
  simpa [factor, hi, hj, h] using hval

theorem factor_mul (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    D.factor i j x * D.equation i x = D.equation j x := by
  let h := D.agree i j x hi hj
  have he := h.choose_spec.2.2.self_of_nhds
  simpa [factor, hi, hj, h] using he.symm

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem contMDiffAt_factor (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) :
    ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (D.factor i j) x := by
  let h := D.agree i j x hi hj
  let u := h.choose
  have hu := h.choose_spec.1
  have he := h.choose_spec.2.2
  apply hu.congr_of_eventuallyEq
  filter_upwards [(D.domain i).isOpen.mem_nhds hi, (D.domain j).isOpen.mem_nhds hj,
    eventually_contMDiffAt_scalar hu, he.eventually_nhds] with y hyi hyj huy hey
  exact D.factor_eq hyi hyj huy.continuousAt hey

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem factor_self (hi : x ∈ D.domain i) : D.factor i i x = 1 := by
  apply D.factor_eq hi hi continuousAt_const
  filter_upwards with y
  simp

theorem factor_comp (hi : x ∈ D.domain i) (hj : x ∈ D.domain j) (hk : x ∈ D.domain k) :
    D.factor i k x = D.factor j k x * D.factor i j x := by
  apply D.factor_eq hi hk ((D.contMDiffAt_factor hj hk).mul
    (D.contMDiffAt_factor hi hj)).continuousAt
  filter_upwards [(D.domain i).isOpen.mem_nhds hi, (D.domain j).isOpen.mem_nhds hj,
    (D.domain k).isOpen.mem_nhds hk] with y hyi hyj hyk
  have h1 := D.factor_mul hyi hyj
  have h2 := D.factor_mul hyj hyk
  rw [← h2, ← h1]
  simp only [Pi.mul_apply]
  ring

/-- The line whose distinguished section has these local equations. -/
def line : LineCocycle E M ι where
  domain := D.domain
  indexAt := D.indexAt
  mem_domain := D.mem_domain
  factor := D.factor
  regular _ _ _ hx := (D.contMDiffAt_factor hx.1 hx.2).contMDiffWithinAt
  self _ _ hi := D.factor_self hi
  comp _ _ _ _ hi hj hk := D.factor_comp hi hj hk

theorem value_mem : (fun x ↦ D.equation (D.indexAt x) x) ∈ D.line.sections := by
  apply (D.line.mem_sections_iff).mpr
  intro i y hy
  have he : ∀ᶠ z in 𝓝 y,
      D.line.coeff (fun x ↦ D.equation (D.indexAt x) x) i z = D.equation i z := by
    filter_upwards [(D.domain i).isOpen.mem_nhds hy] with z hz
    exact D.factor_mul (D.mem_domain z) hz
  exact ((D.regular i y hy).congr_of_eventuallyEq he).contMDiffWithinAt

/-- The canonical section of the line of an effective divisor. -/
def canonicalSection : D.line.sections := ⟨_, D.value_mem⟩

theorem coeff_canonicalSection (hi : x ∈ D.domain i) :
    D.line.coeff D.canonicalSection.val i x = D.equation i x := by
  exact D.factor_mul (D.mem_domain x) hi

theorem dense_ne_zero : Dense {x | D.canonicalSection.val x ≠ 0} := by
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_forall
  intro x
  apply mem_closure_iff_frequently.mpr
  apply ((D.nonzero (D.indexAt x) x (D.mem_domain x)).and_eventually
    ((D.domain (D.indexAt x)).isOpen.mem_nhds (D.mem_domain x))).mono
  intro y hy
  have h := D.factor_mul (D.mem_domain y) hy.2
  intro hz
  apply hy.1
  change D.equation (D.indexAt y) y = 0 at hz
  rw [hz, mul_zero] at h
  exact h.symm

end CartierEquations
end ComplexGeometry
