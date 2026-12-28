module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Cokernels of embeddings of short exact sequences
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] {S T : ShortComplex C}

/-- The cokernel row of a monomorphism between short exact rows is
again short exact. -/
theorem shortExact_cokernel (i : S ⟶ T) [Mono i] (h : S.ShortExact) (k : T.ShortExact) :
    (cokernel i).ShortExact := by
  let s : SnakeInput C :=
    { L₀ := kernel i
      L₁ := S
      L₂ := T
      L₃ := cokernel i
      v₀₁ := kernel.ι i
      v₁₂ := i
      v₂₃ := cokernel.π i
      w₀₂ := kernel.condition i
      w₁₃ := cokernel.condition i
      h₀ := kernelIsKernel i
      h₃ := cokernelIsCokernel i
      L₁_exact := h.exact
      epi_L₁_g := h.epi_g
      L₂_exact := k.exact
      mono_L₂_f := k.mono_f }
  have hz : IsZero s.L₀.X₃ := π₃.map_isZero (isZero_kernel_of_mono i)
  have := k.epi_g
  have : Epi s.v₂₃.τ₃ := inferInstanceAs (Epi (π₃.map (cokernel.π i)))
  have he : Epi (s.v₂₃.τ₂ ≫ s.L₃.g) := by
    rw [s.v₂₃.comm₂₃]
    exact inferInstanceAs (Epi (T.g ≫ s.v₂₃.τ₃))
  exact ShortExact.mk' s.L₃_exact (s.L₂'_exact.mono_g (hz.eq_of_src _ _))
    (epi_of_epi s.v₂₃.τ₂ s.L₃.g)

end InjectiveHorseshoe

end ComplexGeometry
