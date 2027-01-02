module

public import ComplexGeometry.Curve.Point.Kernel
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import ComplexGeometry.LineBundle.Section.Identity
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import ComplexGeometry.Curve.Point.Sequence

/-!
# The module of a line restricted to an effective divisor

The quotient is taken on the ambient manifold. Its definition retains
nilpotents when the defining section has multiple components.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

namespace LineCocycle

variable {E ι κ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
  (s : L.sections) (K : LineCocycle E M κ)

/-- The sheaf of a line restricted to the divisor of a section, pushed
forward to the ambient space. -/
abbrev divisorModule : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  cokernel (contractSection s K).moduleMap

/-- The structure module of the divisor, including all multiplicities. -/
abbrev divisorStructureModule : SheafOfModules.{0} (holomorphicStructureSheaf E M) :=
  divisorModule s (trivial E M)

/-- The quotient map onto the restricted line. -/
abbrev divisorProjection : K.moduleSheaf ⟶ divisorModule s K :=
  cokernel.π (contractSection s K).moduleMap

theorem contractSection_comp_divisorProjection :
    (contractSection s K).moduleMap ≫ divisorProjection s K = 0 :=
  cokernel.condition _

def divisorSequence : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M)) :=
  ShortComplex.mk _ _ (contractSection_comp_divisorProjection s K)

theorem exact_divisorSequence : (divisorSequence s K).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)

variable {s}

theorem injective_contractSection_mapOn_of_dense (hd : Dense {x | s.val x ≠ 0}) (V : Opens M) :
    Injective ((contractSection s K).mapOn V) := by
  intro u v he
  have hd' : Dense {x : V | s.val x.val ≠ 0} :=
    hd.preimage V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
  apply ((L.homLine K).restrict V).eq_of_dense hd'
  intro x hx
  have hh := congrFun (congrArg Subtype.val he) x
  simp only [Hom.mapOn_apply,contractSection_apply] at hh
  exact mul_left_cancel₀ hx hh

theorem mono_contractSection_of_dense (hd : Dense {x | s.val x ≠ 0}) :
    Mono (contractSection s K).moduleMap := by
  constructor
  intro Z f g he
  ext U t
  apply injective_contractSection_mapOn_of_dense K hd (unop U)
  exact congrArg (fun q ↦ q.val.app U t) he

theorem shortExact_divisorSequence (hd : Dense {x | s.val x ≠ 0}) :
    (divisorSequence s K).ShortExact :=
  ShortComplex.ShortExact.mk' (exact_divisorSequence s K)
    (mono_contractSection_of_dense K hd) (inferInstanceAs (Epi (divisorProjection s K)))

end LineCocycle

end ComplexGeometry
