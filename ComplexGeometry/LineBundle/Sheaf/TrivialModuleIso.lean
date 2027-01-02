module

public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Sheaf.Basic
import ComplexGeometry.LineBundle.Section.Operations
import ComplexGeometry.LineBundle.Sheaf.LocallyFree

/-!
# The trivial line and the unit of the category of modules
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace ComplexGeometry

namespace LineCocycle

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M]

/-- The coefficient in the global preferred frame. -/
def trivialModuleIso :
    (trivial E M).moduleSheaf ≅ SheafOfModules.unit (holomorphicStructureSheaf E M) :=
  (SheafOfModules.forget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W ↦ ((trivial E M).localCoeffEquiv (i := ()) (U := unop W) le_top).toModuleIso) (by
        intro A B j
        ext
        rfl
      ))

theorem trivialModuleIso_hom_apply {U : Opens M} (s : (trivial E M).sectionsOn U) (x : U) :
    (show HolomorphicFunction E U from (trivialModuleIso E M).hom.val.app (op U) s).val x = s.val x := by
  change (show HolomorphicFunction E U from
    (((SheafOfModules.forget _).map (trivialModuleIso E M).hom).app (op U)) s).val x = _
  simp only [trivialModuleIso, Functor.preimageIso_hom, Functor.map_preimage]
  change (trivial E M).localCoeffEquiv (i := ()) (U := U) le_top s x = _
  simpa [trivial] using (trivial E M).localCoeffEquiv_apply (i := ()) (U := U) le_top s x

theorem trivialModuleIso_inv_apply {U : Opens M} (g : HolomorphicFunction E U) (x : U) :
    ((trivialModuleIso E M).inv.val.app (op U) g : (trivial E M).sectionsOn U).val x = g x := by
  let s : (trivial E M).sectionsOn U := (trivialModuleIso E M).inv.val.app (op U) g
  have hh : (show HolomorphicFunction E U from (trivialModuleIso E M).hom.val.app (op U) s) = g := by
    have he := congrArg (fun k ↦ k.val.app (op U) g) (trivialModuleIso E M).inv_hom_id
    exact he
  have he := congrArg (fun u : HolomorphicFunction E U ↦ u x) hh
  exact (trivialModuleIso_hom_apply E M s x).symm.trans he

end LineCocycle

end ComplexGeometry
