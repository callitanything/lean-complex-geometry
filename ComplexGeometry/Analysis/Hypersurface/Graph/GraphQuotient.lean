module

import ComplexGeometry.Analysis.Hypersurface.Graph.GraphVanishing
import ComplexGeometry.Analysis.Hypersurface.Reduced.ReducedSupport
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ComplexGeometry.Analysis.Hypersurface.Graph.GraphBranches
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Positivity.Finset

/-!
# The local ring cut out by a reduced equation in a union of graphs
-/

public section

open Function Filter Set SeveralComplexVariables SeveralComplexVariables.AnalyticGerm
open scoped Topology

namespace ComplexGeometry

namespace GraphBranches

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {x : E} {z : ℂ} {Z : Set (E × ℂ)} [Finite ι] (G : GraphBranches x z Z ι)

variable [FiniteDimensional ℂ E] {u : E × ℂ → ℂ} (hu : AnalyticAt ℂ u (x, z))
  (hs : Squarefree (ofAnalyticAt u hu)) (hZ : ∀ᶠ p in 𝓝 (x, z), p ∈ Z ↔ u p = 0)

include hs hZ

theorem ker_restrict :
    RingHom.ker G.restrict.toRingHom = Ideal.span {ofAnalyticAt u hu} := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  obtain ⟨v, hv, rfl⟩ := exists_rep a
  change G.restrict (ofAnalyticAt v hv) = 0 ↔ _
  rw [G.restrict_eq_zero_iff hv]
  constructor
  · intro h
    apply dvd_germ_of_squarefree hu hv hs
    filter_upwards [h, hZ] with p hp hz hp0
    exact hp (hz.mpr hp0)
  · rintro ⟨q, hq⟩
    obtain ⟨w, hw, rfl⟩ := exists_rep q
    have he : v =ᶠ[𝓝 (x, z)] u * w := by
      apply ofAnalyticAt_eq_iff.mp
      rw [ofAnalyticAt_mul]
      exact hq
    filter_upwards [he, hZ] with p hp hz hpZ
    change v p = u p * w p at hp
    rw [hp, hz.mp hpZ, zero_mul]

theorem exists_quotientEquiv :
    ∃ e : (AnalyticGerm ℂ (x, z) ⧸ Ideal.span {ofAnalyticAt u hu}) ≃+* G.ring,
      ∀ b, (e (Ideal.Quotient.mk _ b)).val = G.restrict b := by
  let e := (Ideal.quotEquivOfEq (G.ker_restrict hu hs hZ).symm).trans
    G.restrict.toRingHom.quotientKerEquivRange
  refine ⟨e, ?_⟩
  intro b
  rfl

end GraphBranches

end ComplexGeometry
