module

public import ComplexGeometry.Divisor.Structure.DivisorStalk
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Local intersection algebras and the common zero set
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite Module

namespace LineCocycle

variable {E ι κ ν : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  (s : L.sections) (t : K.sections) (A : LineCocycle E M ν) (x : M)

/-- The scheme-theoretic intersection, described by the two equations in the chosen frames. -/
@[expose] def intersectionIdeal : Ideal (holomorphicGerms E x) :=
  Ideal.span {sectionGerm s x,sectionGerm t x}

abbrev IntersectionAlgebra := ↥(holomorphicGerms E x) ⧸ intersectionIdeal s t x

/-- Local intersection multiplicity, to be used at isolated intersections where the
local algebra is finite-dimensional. This definition also gives zero off the intersection. -/
@[expose] def localIntersection : ℕ := finrank ℂ (IntersectionAlgebra s t x)

/-- The set of points where both sections vanish. -/
@[expose] def commonZeros : Set M := {y | s.val y = 0 ∧ t.val y = 0}

theorem intersectionIdeal_comm : intersectionIdeal s t x = intersectionIdeal t s x :=
  Ideal.span_pair_comm

theorem localIntersection_comm : localIntersection s t x = localIntersection t s x := by
  unfold localIntersection IntersectionAlgebra
  rw [intersectionIdeal_comm]

theorem intersectionIdeal_ne_top_iff : intersectionIdeal s t x ≠ ⊤ ↔ x ∈ commonZeros s t := by
  constructor
  · intro he
    constructor
    · by_contra hn
      have h : IsUnit (sectionGerm s x) :=
        (holomorphicGerms.isUnit_iff _).mpr (by simpa)
      exact he (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) h)
    · by_contra hn
      have h : IsUnit (sectionGerm t x) :=
        (holomorphicGerms.isUnit_iff _).mpr (by simpa)
      exact he (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) h)
  · rintro ⟨hs,ht⟩ he
    have hm : 1 ∈ intersectionIdeal s t x := he.symm ▸ Submodule.mem_top
    obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hm
    have hh := congrArg holomorphicGerms.value hab
    simp [hs,ht] at hh

theorem nontrivial_intersectionAlgebra_iff :
    Nontrivial (IntersectionAlgebra s t x) ↔ x ∈ commonZeros s t := by
  rw [← intersectionIdeal_ne_top_iff]
  exact Ideal.Quotient.nontrivial_iff

theorem localIntersection_eq_zero (hx : x ∉ commonZeros s t) : localIntersection s t x = 0 := by
  have : Subsingleton (IntersectionAlgebra s t x) := not_nontrivial_iff_subsingleton.mp
    (mt (nontrivial_intersectionAlgebra_iff s t x).mp hx)
  exact finrank_zero_of_subsingleton

theorem localIntersection_pos_iff [FiniteDimensional ℂ (IntersectionAlgebra s t x)] :
    0 < localIntersection s t x ↔ x ∈ commonZeros s t :=
  finrank_pos_iff.trans (nontrivial_intersectionAlgebra_iff s t x)

end LineCocycle

end ComplexGeometry
