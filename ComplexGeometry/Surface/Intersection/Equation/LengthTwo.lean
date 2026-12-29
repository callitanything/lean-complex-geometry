module

public import ComplexGeometry.Surface.Intersection.Equation.LengthOne

/-!
# The maximal ideal of a quotient of length at most two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicGerms

open Module

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M}

/-- Once a nonzero residue class in the maximal ideal has been fixed,
every other class in that ideal is its scalar multiple. -/
theorem exists_smul_sub_mem_of_length_le_two {I : Ideal (holomorphicGerms E x)}
    (hI : ∀ a ∈ I, value a = 0) [FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ I)]
    (h : finrank ℂ (↥(holomorphicGerms E x) ⧸ I) ≤ 2)
    {a b : holomorphicGerms E x} (ha : value a = 0) (hb : value b = 0) (hn : a ∉ I) :
    ∃ c : ℂ, b - c • a ∈ I := by
  let p := (Ideal.Quotient.liftₐ I value hI).toLinearMap
  let q := Ideal.Quotient.mkₐ ℂ I
  have hsur : Surjective p := fun c ↦ ⟨q (algebraMap ℂ _ c),rfl⟩
  let u : p.ker := ⟨q a,ha⟩
  let v : p.ker := ⟨q b,hb⟩
  have hu : u ≠ 0 := fun he ↦ hn (Ideal.Quotient.eq_zero_iff_mem.mp
    (show q a = 0 from congrArg Subtype.val he))
  have : Nontrivial p.ker := ⟨u,0,hu⟩
  have hd : finrank ℂ p.ker = 1 := by
    have he := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur,finrank_top,finrank_self] at he
    have hp := finrank_pos (R := ℂ) (M := p.ker)
    omega
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' u hu).mp hd v
  refine ⟨c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q _ = 0
  rw [map_sub,map_smul,sub_eq_zero]
  exact (congrArg Subtype.val hc).symm

end ComplexGeometry.holomorphicGerms
