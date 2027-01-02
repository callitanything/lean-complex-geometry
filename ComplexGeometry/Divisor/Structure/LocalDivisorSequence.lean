module

import ComplexGeometry.Divisor.Equation.LocalContraction
import ComplexGeometry.Sheaf.Module.Frame.FrameScalar
import ComplexGeometry.Divisor.Restriction.DivisorTraceSequence
import ComplexGeometry.Sheaf.Fiber.Structure.ExactLocalEquation
public import ComplexGeometry.Divisor.Structure.DivisorFunctions
public import ComplexGeometry.Sheaf.InverseImage.Along.LocalScalarAlong

/-!
# The exact divisor sequence in a trivialization along the support
-/

public section

open CategoryTheory Opposite TopologicalSpace
open Oka Oka.Stein Oka.Transfer Oka.AnalyticSheaf Oka.Cartan Oka.Grauert
open Oka.Grauert.Serre Resolution
open ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open scoped ContDiff Manifold
open Set

namespace ComplexGeometry

namespace LineCocycle

open DirectImage

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} (s : L.sections) {D : Opens M} {j : ι} (e : D ≤ L.domain j) (Z : Set M)
  (hZ : Z ⊆ (D : Set M)) (hd : Dense {x | s.val x ≠ 0})

include hd in
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem shortExact_localDivisorSequence :
    ∃ hz : localScalarAlong (Trace.incl (X := TopCat.of M) Z) (Trace.top_le_tr hZ)
        (R := holomorphicStructureSheaf E M) (L.localCoeffEquiv e (L.toOpen D s))
        (SheafOfModules.unit (holomorphicStructureSheaf E M)) ≫
      BaseMap.adjoint (Trace.incl (X := TopCat.of M) Z) (divisorRestrictionMap s Z) = 0,
      (ShortComplex.mk _ _ hz).ShortExact := by
  let i := Trace.incl (X := TopCat.of M) Z
  obtain ⟨t, ht, he⟩ := exists_frame_contractSection s e
  obtain ⟨a, ha⟩ := ht.exists_scalar_square i (Trace.top_le_tr hZ)
    (contractSection s (trivial E M)).moduleMap (trivialModuleIso E M).inv
    (L.localCoeffEquiv e (L.toOpen D s)) he
  obtain ⟨hz, hT⟩ := shortExact_divisorTrace s Z hd
  let T := ShortComplex.mk
    ((BaseMap.inv i).map (additiveSheafMap (contractSection s (trivial E M)).moduleMap))
    ((BaseMap.inv i).map (additiveSheafMap (divisorProjection s (trivial E M))) ) hz
  have hT' : T.ShortExact := hT
  let j : (BaseMap.inv i).obj (holomorphicAdditiveSheaf E M) ≅ T.X₂ := (BaseMap.inv i).mapIso
    ((SheafOfModules.toSheaf (holomorphicStructureSheaf E M)).mapIso (trivialModuleIso E M).symm)
  have hq : j.hom ≫ T.g = BaseMap.adjoint i (divisorRestrictionMap s Z) := by
    rw [adjoint_divisorRestrictionMap]
    change (BaseMap.inv i).map (additiveSheafMap (trivialModuleIso E M).inv) ≫
      (BaseMap.inv i).map (additiveSheafMap (divisorProjection s (trivial E M))) = _
    rw [← Functor.map_comp]
  let F := (BaseMap.inv i).obj (holomorphicAdditiveSheaf E M)
  let f : F ⟶ F := localScalarAlong i (Trace.top_le_tr hZ)
    (L.localCoeffEquiv e (L.toOpen D s)) (SheafOfModules.unit (holomorphicStructureSheaf E M))
  let q : F ⟶ T.X₃ := BaseMap.adjoint i (divisorRestrictionMap s Z)
  have ha' : f ≫ j.hom = a.hom ≫ T.f := ha
  have hq' : j.hom ≫ T.g = q := hq
  have hf : ∃ z : f ≫ q = 0, (ShortComplex.mk f q z).ShortExact :=
    @shortExact_localEquation (TopCat.of Z) T hT' F f q a j ha' hq'
  exact hf

end LineCocycle

end ComplexGeometry
