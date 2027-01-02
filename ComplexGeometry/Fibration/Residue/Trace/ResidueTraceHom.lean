module

import ComplexGeometry.Fibration.Residue.Trace.ResidueTraceRestriction
public import ComplexGeometry.LineBundle.Pullback.PullbackUnit
public import ComplexGeometry.Fibration.Residue.Trace.OpenResidueTrace

/-!
# Descent of the residue functional through the relations on lifts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite

namespace LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable [T2Space D] (hcl : IsClosedMap (p ∘ j)) (hf : ∀ t, ((p ∘ j) ⁻¹' {t}).Finite)
variable (η : (canonicalLine E M).sections)

def residueTraceModule (U : Opens B) :
    ((holomorphicPushforward (hp.comp hj)).obj (L.pullback hj).moduleSheaf).val.obj (op U) →ₗ[
      (holomorphicStructureSheaf ℂ B).obj.obj (op U)]
      (canonicalLine ℂ B).moduleSheaf.val.obj (op U) where
  toFun := residueTraceOn e hp s hj hz hdj hds hcl hf U
    ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η)
  map_add' := (residueTraceOn e hp s hj hz hdj hds hcl hf U
    ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η)).map_add
  map_smul' a v := residueTraceOn_smul_right e hp s hj hz hdj hds hcl hf U a
    ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η) v

/-- The trace of the horizontal residue against a fixed two-form. -/
def residueTraceHom :
    (holomorphicPushforward (hp.comp hj)).obj (L.pullback hj).moduleSheaf ⟶
      (canonicalLine ℂ B).moduleSheaf where
  val :=
    { app := fun U ↦
        show ((holomorphicPushforward (hp.comp hj)).obj (L.pullback hj).moduleSheaf).val.obj U ⟶
          (canonicalLine ℂ B).moduleSheaf.val.obj U from
          ModuleCat.homEquiv.symm (residueTraceModule e hp s hj hz hdj hds hcl hf η (unop U))
      naturality := by
        intro U V i
        ext v
        exact residueTraceOn_restrict e hp s hj hz hdj hds hcl hf (leOfHom i.unop)
          ((canonicalLine E M).toOpen (fiberTube hp.continuous (unop U)) η) v
    }

theorem residueTraceHom_app (U : Opens B)
    (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)) :
    (show (canonicalLine ℂ B).sectionsOn U from
      (residueTraceHom e hp s hj hz hdj hds hcl hf η).val.app (op U) v) =
      residueTraceOn e hp s hj hz hdj hds hcl hf U
        ((canonicalLine E M).toOpen (fiberTube hp.continuous U) η) v := rfl

theorem pullbackUnit_comp_residueTraceHom [T2Space M] (hpr : IsProperMap p)
    (hjj : Injective j) (hs : ∀ x, s.val x = 0 → x ∈ range j) :
    (holomorphicPushforward hp).map (L.pullbackUnit hj) ≫
      residueTraceHom e hp s hj hz hdj hds hcl hf η = 0 := by
  ext U v
  let W := fiberTube hp.continuous (unop U)
  change residueTraceOn e hp s hj hz hdj hds hcl hf (unop U)
    ((canonicalLine E M).toOpen W η)
    (show (L.pullback hj).sectionsOn (fiberTube hj.continuous W) from
      (L.pullbackUnit hj).val.app (op W) v) = 0
  erw [pullbackUnit_app]
  exact residueTraceOn_pullback e hp s hj hz hdj hds hcl hf hpr hjj hs (unop U)
    ((canonicalLine E M).toOpen W η) v

end LineCocycle

end ComplexGeometry
