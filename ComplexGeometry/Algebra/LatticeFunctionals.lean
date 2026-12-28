module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Real linear extension of characters on a full lattice
-/

@[expose] public noncomputable section

open Module Function

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Restrict a real linear functional to a lattice. -/
def latticeRestriction : Module.Dual ℝ E →ₗ[ℝ] (L →+ ℝ) where
  toFun f := f.toAddMonoidHom.comp L.subtype.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A real character on a full lattice extends uniquely by real linearity. -/
theorem latticeRestriction_bijective : Bijective (latticeRestriction L) := by
  classical
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  constructor
  · intro f g h
    apply B.ext
    intro i
    have hi := DFunLike.congr_fun h (b i)
    change f (b i : E) = g (b i : E) at hi
    simpa [B, Module.Basis.ofZLatticeBasis_apply] using hi
  · intro χ
    let f : Module.Dual ℝ E := B.constr ℝ (fun i ↦ χ (b i))
    refine ⟨f, ?_⟩
    have hh : (latticeRestriction L f).toIntLinearMap = χ.toIntLinearMap := by
      apply b.ext
      intro i
      change f (b i : E) = χ (b i)
      rw [← Module.Basis.ofZLatticeBasis_apply ℝ L b i]
      exact B.constr_basis ℝ _ i
    ext x
    exact DFunLike.congr_fun hh x

end ComplexGeometry
