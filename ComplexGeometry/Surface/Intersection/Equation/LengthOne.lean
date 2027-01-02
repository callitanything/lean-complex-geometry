module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ComplexGeometry.Manifold.Germ.HolomorphicGerms

/-!
# Length one and generation of the maximal ideal
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}

open Module
namespace holomorphicGerms

variable {I : Ideal (holomorphicGerms E x)}

theorem finrank_quotient_eq_one_iff (h : ∀ u ∈ I, value u = 0) :
    finrank ℂ (↥(holomorphicGerms E x) ⧸ I) = 1 ↔ ∀ u, value u = 0 → u ∈ I := by
  let q := Ideal.Quotient.mkₐ ℂ I
  have ho : q 1 ≠ 0 := by
    intro he
    have hm := Ideal.Quotient.eq_zero_iff_mem.mp he
    simpa using h 1 hm
  rw [finrank_eq_one_iff_of_ne_zero' (q 1) ho]
  constructor
  · intro ht u hu
    obtain ⟨c,hc⟩ := ht (q u)
    have hh : c • (1 : holomorphicGerms E x) - u ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q _ = 0
      rw [map_sub,map_smul,hc,sub_self]
    have hc0 := h _ hh
    simp [map_smul,hu] at hc0
    rw [hc0,zero_smul,zero_sub] at hh
    simpa using hh
  · intro hh v
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I v
    refine ⟨value u,?_⟩
    have hz : q (value u • 1 - u) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hh _ (by simp))
    rw [map_sub,map_smul,sub_eq_zero] at hz
    exact hz

theorem finrank_pair_eq_one_iff {a b : holomorphicGerms E x}
    (ha : value a = 0) (hb : value b = 0) :
    finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {a,b}) = 1 ↔
      ∀ u, value u = 0 → u ∈ Ideal.span {a,b} := by
  apply finrank_quotient_eq_one_iff
  intro u hu
  obtain ⟨v,w,rfl⟩ := Ideal.mem_span_pair.mp hu
  simp [ha,hb]

end holomorphicGerms

end ComplexGeometry
