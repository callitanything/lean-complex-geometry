module

public import ComplexGeometry.LineBundle.Sheaf.RecoverFrame
public import ComplexGeometry.Curve.Point.Kernel
public import ComplexGeometry.LineBundle.Sheaf.TrivialModuleIso
public import ComplexGeometry.Sheaf.Module.Frame.LocalFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.ReduceModChar
public import ComplexGeometry.Divisor.Structure.DivisorFunctions

/-!
# The local equation of a section as a contraction
-/

public section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

namespace LineCocycle

open DirectImage

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) {D : Opens M} {j : ι} (e : D ≤ L.domain j)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- In the dual local frame evaluation at the section is its defining
function, with order of vanishing unchanged. -/
theorem exists_frame_contractSection :
    ∃ t : (L.homLine (trivial E M)).sectionsOn D,
      HolomorphicModule.IsFrame (L.homLine (trivial E M)).moduleSheaf (U := D) t ∧
        (contractSection s (trivial E M)).moduleMap.val.app (op D) t =
          (trivialModuleIso E M).inv.val.app (op D)
            (L.localCoeffEquiv e (L.toOpen D s)) := by
  have hD : D ≤ (L.homLine (trivial E M)).domain (j, ()) := by
    intro x hx
    exact ⟨e hx, Set.mem_univ x⟩
  let t := (L.homLine (trivial E M)).localFrame hD
  refine ⟨t, (L.homLine (trivial E M)).isFrame_of_ne_zero
    ((L.homLine (trivial E M)).localFrame_ne_zero hD), ?_⟩
  apply Subtype.ext
  funext x
  change ((contractSection s (trivial E M)).mapOn D t).val x = _
  rw [Hom.mapOn_apply, contractSection_apply, trivialModuleIso_inv_apply,
    L.localCoeffEquiv_toOpen]
  simp [t, localFrame_apply, homLine, tensor, power, trivial, coeff, mul_comm,
    L.factor_inv (e x.property) (L.mem_domain x.val)]

end LineCocycle

end ComplexGeometry
