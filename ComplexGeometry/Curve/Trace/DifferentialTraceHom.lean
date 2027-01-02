module

import ComplexGeometry.Curve.Trace.TraceRestriction
public import ComplexGeometry.Curve.Trace.OpenDifferentialTrace
public import ComplexGeometry.LineBundle.Sheaf.Basic

/-!
# The trace as a morphism of modules over the structure sheaf
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

variable {D B : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {q : D → B}
variable [T2Space D] (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hc : IsClosedMap q)
  (hf : ∀ t, (q ⁻¹' {t}).Finite)

def differentialTraceModule (U : Opens B) :
    ((holomorphicPushforward hq).obj (canonicalLine ℂ D).moduleSheaf).val.obj (op U) →ₗ[
      (holomorphicStructureSheaf ℂ B).obj.obj (op U)]
      (canonicalLine ℂ B).moduleSheaf.val.obj (op U) where
  toFun := differentialTraceOn hq hc hf U
  map_add' := (differentialTraceOn hq hc hf U).map_add
  map_smul' a η := differentialTraceOn_smul hq hc hf U a η

def differentialTraceHom :
    (holomorphicPushforward hq).obj (canonicalLine ℂ D).moduleSheaf ⟶
      (canonicalLine ℂ B).moduleSheaf where
  val :=
    { app := fun U ↦
        show ((holomorphicPushforward hq).obj (canonicalLine ℂ D).moduleSheaf).val.obj U ⟶
          (canonicalLine ℂ B).moduleSheaf.val.obj U from
          ModuleCat.homEquiv.symm (differentialTraceModule hq hc hf (unop U))
      naturality := by
        intro U V i
        ext η
        exact differentialTraceOn_restrict hq hc hf (leOfHom i.unop) η
    }

theorem differentialTraceHom_app (U : Opens B)
    (η : (canonicalLine ℂ D).sectionsOn (fiberTube hq.continuous U)) :
    (show (canonicalLine ℂ B).sectionsOn U from
      (differentialTraceHom hq hc hf).val.app (op U) η) =
      differentialTraceOn hq hc hf U η := rfl

end ComplexGeometry
