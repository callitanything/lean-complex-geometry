module

import ComplexGeometry.Algebra.AbelianGroup.IndependentRationalPair
import ComplexGeometry.Algebra.AbelianGroup.RangeMultiples
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ComplexGeometry.Algebra.AbelianGroup.IntegerBasisPair

/-!
# A dimension bound turning the two integral lifts into an isomorphism
-/

public section

open Function

namespace ComplexGeometry

variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]
  {g d : G} (h : IsIntegerBasisPair g d) (f : G →+ V)
  {W : Type*} [AddCommGroup W] [Module ℚ W] (l : W →ₗ[ℚ] V)

include h in
theorem IsIntegerBasisPair.bijective_of_multiples_mem_range
    [FiniteDimensional ℚ W] (hw : Module.finrank ℚ W ≤ 2) (hf : Function.Injective f)
    (hV : ∀ v : V, ∃ (m : ℕ) (_ : 0 < m) (z : G), f z = m • v)
    {n : ℕ} (hn : 0 < n) (hg : n • f g ∈ LinearMap.range l) (hd : n • f d ∈ LinearMap.range l) :
    Function.Bijective l := by
  have hs : Function.Surjective l := h.surjective_of_multiples_mem_range f l hV hn hg hd
  let : FiniteDimensional ℚ V := FiniteDimensional.of_surjective l hs
  have hv : 2 ≤ Module.finrank ℚ V := by
    simpa using (h.linearIndependent_rational f hf).fintype_card_le_finrank
  have hl : Module.finrank ℚ V ≤ Module.finrank ℚ W :=
    LinearMap.finrank_le_finrank_of_surjective hs
  have heq : Module.finrank ℚ W = Module.finrank ℚ V := by omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).2 hs, hs⟩

end ComplexGeometry
