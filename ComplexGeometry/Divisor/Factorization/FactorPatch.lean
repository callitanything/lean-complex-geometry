module

import ComplexGeometry.AnalyticSet.Equation.MarkedPair
import ComplexGeometry.LineBundle.Section.AssociatedSections
import ComplexGeometry.AnalyticSet.Equation.LocalFactorization
public import ComplexGeometry.Analysis.Hypersurface.Reduced.MarkedEquation
public import ComplexGeometry.AnalyticSet.Equation.ReducedPair
public import ComplexGeometry.LineBundle.Basic

/-!
# One patch of a simultaneous factorization

The weights are determined at a center on the zero set of the scalar
function. The section is read in a fixed frame throughout the patch.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}

/-- One holomorphic presentation and transverse arcs near its center. -/
structure FactorPatch (T : M → ℂ) (s : L.sections) where
  center : M
  zero : T center = 0
  domain : Opens M
  mem_domain : center ∈ domain
  frame : ι
  subset : domain ≤ L.domain frame
  n : ℕ
  factors : Fin n → M → ℂ
  m : Fin n → ℕ
  a : Fin n → ℕ
  pair : ∀ x ∈ domain, HasReducedPairAt E T (L.coeff s.val frame) factors m a x
  transverse : ∀ i : Fin n, ∃ᶠ y in 𝓝 center,
    (∀ w, w ≠ (m i, a i) → markedEquation factors m a w y ≠ 0) ∧
    ∃ c : ℂ → M, c 0 = y ∧ ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0 ∧
      analyticOrderAt (markedEquation factors m a (m i, a i) ∘ c) 0 = 1

variable {T : M → ℂ} {s : L.sections} {x : M}

namespace FactorPatch

variable (P : FactorPatch T s)

/-- Pair of multiplicities, with the scalar function first. -/
def weight (i : Fin P.n) : ℕ × ℕ := (P.m i, P.a i)

/-- Local equation for all branches of a given weight. -/
noncomputable def equation (w : ℕ × ℕ) : M → ℂ :=
  markedEquation P.factors P.m P.a w

theorem nonempty : Nonempty (Fin P.n) := by
  exact (P.pair P.center P.mem_domain).nonempty P.zero

theorem positive (i : Fin P.n) : 0 < (P.weight i).1 := by
  exact (P.pair P.center P.mem_domain).factors.positive i

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem agree (Q : FactorPatch T s) (hx : x ∈ P.domain) (hy : x ∈ Q.domain)
    (w : ℕ × ℕ) : LocallyAssociatedAt E (P.equation w) (Q.equation w) x := by
  exact (P.pair x hx).associated_marked (Q.pair x hy) (LocallyAssociatedAt.refl T x)
    (locallyAssociatedAt_coeff L s.val (P.subset hx) (Q.subset hy)) w

end FactorPatch

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

theorem exists_factorPatch (ht : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ T x)
    (hz : T x = 0) (hn : ¬ T =ᶠ[𝓝 x] 0)
    (hs : ∀ᶠ y in 𝓝 x, s.val y = 0 → T y = 0) :
    ∃ P : FactorPatch T s, P.center = x := by
  let i := L.indexAt x
  have hix : x ∈ L.domain i := L.mem_domain x
  have hcoef : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (L.coeff s.val i) x :=
    ((L.mem_sections_iff.mp s.property) i x hix).contMDiffAt ((L.domain i).isOpen.mem_nhds hix)
  have hsupport : ∀ᶠ y in 𝓝 x, L.coeff s.val i y = 0 → T y = 0 := by
    filter_upwards [hs, (L.domain i).isOpen.mem_nhds hix] with y hy hyi hzero
    exact hy ((L.coeff_eq_zero_iff s.val hyi).mp hzero)
  obtain ⟨n, factors, m, a, hpair, harcs⟩ := exists_local_reduced_pair ht hcoef hn hsupport
  obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp (hpair.and ((L.domain i).isOpen.mem_nhds hix))
  refine ⟨⟨x, hz, ⟨U, hUopen⟩, hxU, i, ?_, n, factors, m, a, ?_, harcs⟩, rfl⟩
  · intro y hy
    exact (hU hy).2
  · intro y hy
    exact (hU hy).1

end ComplexGeometry.LineCocycle
