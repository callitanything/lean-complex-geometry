module

public import ComplexGeometry.LineBundle.Determinant.DeterminantLine
import ComplexGeometry.LineBundle.Pullback.PullbackOpen
public import ComplexGeometry.LineBundle.Section.Restriction

/-!
# The exterior product of local and global sections in top degree
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open Oka.Transfer
open scoped Topology ContDiff Manifold

namespace ComplexGeometry

namespace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {I : Type} [Fintype I] [DecidableEq I] {ι κ : Type*}

namespace TupleCover

variable (C : TupleCover N I ι) (D : TupleCover N I κ)
  {U V : Opens X} {i : ι} {j : κ} {x : X}

theorem wedgeValue_mem_on (v : I → onOpen N U) :
    C.wedgeValue v ∘ (Subtype.val : U → X) ∈ C.detLine.sectionsOn U := by
  apply C.detLine.mem_sectionsOn_iff_coeff.mpr
  intro i
  apply ((C.basis i).contMDiffOn_det v).congr
  intro x hx
  exact C.coeff_wedgeValue v hx.1 hx.2

set_option backward.isDefEq.respectTransparency false in
theorem wedgeValue_mem (v : I → onOpen N ⊤) : C.wedgeValue v ∈ C.detLine.sections := by
  apply C.detLine.mem_sections_iff.mpr
  intro i
  change ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (C.detLine.coeff (C.wedgeValue v) i) (C.domain i)
  rw [← Set.univ_inter (C.domain i : Set X)]
  apply ((C.basis i).contMDiffOn_det v).congr
  intro x hx
  exact C.coeff_wedgeValue v (by trivial) hx.2

/-- The top exterior product of global sections. -/
def wedgeSection (v : I → onOpen N ⊤) : C.detLine.sections :=
  ⟨C.wedgeValue v, C.wedgeValue_mem v⟩

theorem wedgeSection_ne_zero_iff (v : I → onOpen N ⊤) :
    C.wedgeSection v ≠ 0 ↔ ∃ (x : X) (i : ι), x ∈ C.domain i ∧
      LinearIndependent ℂ (fun j ↦ (C.basis i).value (v j) x) := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply Subtype.ext
    funext x
    change C.wedgeValue v x = 0
    by_contra hz
    exact hn ⟨x, C.indexAt x, C.mem_domain x,
      (C.wedgeValue_ne_zero_iff v (by trivial) (C.mem_domain x)).mp hz⟩
  · rintro ⟨x, i, hi, hli⟩ he
    have hz := (C.wedgeValue_ne_zero_iff v (by trivial) hi).mpr hli
    apply hz
    have hh := congrArg (fun q : C.detLine.sections ↦ q.val x) he
    exact hh

end TupleCover

end HolomorphicModule

end ComplexGeometry
