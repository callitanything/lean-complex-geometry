module

import ComplexGeometry.Manifold.Meromorphic.ReducedFractionUnit
public import ComplexGeometry.Divisor.Equation.CartierEquations
public import ComplexGeometry.Manifold.Meromorphic.ReducedFraction
import ComplexGeometry.Manifold.Germ.GermPersistence

/-!
# The denominator divisor of a meromorphic function
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M] {x a : M} {f g : M → ℂ}

namespace MeromorphicFunction

open holomorphicGerms

variable (F : meromorphicFunctions E M)

/-- Denominators of reduced pairs cut out an effective Cartier divisor.
The cover is indexed by the ambient points. -/
theorem exists_cartier_denominator :
    ∃ (D : CartierEquations E M M) (p : M → M → ℂ),
      ∀ i x, x ∈ D.domain i → ReducedAt E F.val (p i) (D.equation i) x := by
  choose p q hp using exists_reduced_representatives F
  let U : M → Opens M := fun i ↦
    ⟨interior {y | ReducedAt E F.val (p i) (q i) y}, isOpen_interior⟩
  have hu (i : M) : i ∈ U i := mem_interior_iff_mem_nhds.mpr (hp i)
  have h (i y : M) (hy : y ∈ U i) : ReducedAt E F.val (p i) (q i) y := interior_subset hy
  refine ⟨{
    domain := U
    indexAt := id
    mem_domain := hu
    equation := q
    regular := fun i y hy ↦ (h i y hy).second
    nonzero := fun i y hy ↦ ?_
    agree := fun i j y hi hj ↦ (h i y hi).associated_denominators (h j y hj) }, p, h⟩
  exact Filter.not_eventually.mp ((ofFun_eq_zero_iff (h i y hy).second).not.mp
    (h i y hy).nonzero)

variable {F} {ι : Type*} {D : CartierEquations E M ι} {p : ι → M → ℂ}

/-- The transition functions of the denominator also glue the numerators. -/
theorem exists_numerator_section
    (h : ∀ i x, x ∈ D.domain i → ReducedAt E F.val (p i) (D.equation i) x) :
    ∃ s : D.line.sections, ∀ i x, x ∈ D.domain i → D.line.coeff s.val i x = p i x := by
  let u := fun y ↦ p (D.indexAt y) y
  have he (i x) (hx : x ∈ D.domain i) : D.line.coeff u i x = p i x := by
    obtain ⟨w, hw, _, hq, hp⟩ :=
      (h (D.indexAt x) x (D.mem_domain x)).exists_unit (h i x hx)
    change D.factor (D.indexAt x) i x * p (D.indexAt x) x = _
    rw [D.factor_eq (D.mem_domain x) hx hw.continuousAt hq]
    exact hp.self_of_nhds.symm
  have hu : u ∈ D.line.sections := by
    apply D.line.mem_sections_iff.mpr
    intro i x hx
    have hh : D.line.coeff u i =ᶠ[𝓝 x] p i := by
      filter_upwards [(D.domain i).isOpen.mem_nhds hx] with y hy
      exact he i y hy
    exact ((h i x hx).first.congr_of_eventuallyEq hh).contMDiffWithinAt
  exact ⟨⟨u, hu⟩, he⟩

end MeromorphicFunction

end ComplexGeometry
