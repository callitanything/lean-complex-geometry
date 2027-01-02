module

public import ComplexGeometry.LineBundle.Canonical.CanonicalOpenEquiv
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalTube
public import ComplexGeometry.Fibration.Residue.Trace.ResidueAdjunction
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
public import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Manifold.Open.OpenDifferential
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.TypeStar

/-!
# The horizontal residue form on open subsets
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

def residueFormOn (W : Opens M) (η : (canonicalLine E M).sectionsOn W)
    (v : (L.pullback hj).sectionsOn (fiberTube hj.continuous W)) :
    (canonicalLine ℂ D).sectionsOn (fiberTube hj.continuous W) :=
  (canonicalOpenEquiv ℂ _).symm (residueForm e (L.toOpen W s)
    (contMDiff_tubeProjection hj W) (fun y ↦ hz y.val)
    (injective_mfderiv_tubeProjection hj hdj W)
    (surjective_sectionDifferential_tubeProjection s hj hds W)
    (canonicalOpenEquiv E W η) v)

theorem residueFormOn_apply (W : Opens M) (η : (canonicalLine E M).sectionsOn W)
    (v : (L.pullback hj).sectionsOn (fiberTube hj.continuous W))
    (y : fiberTube hj.continuous W) :
    (residueFormOn e s hj hz hdj hds W η v).val y =
      -(normalDeterminant e (modelDifferential ℂ E j y.val) (sectionDifferential s (j y.val)) *
        (η.val (tubeProjection hj.continuous W y) * v.val y)) := by
  erw [residueFormOn, canonicalOpenEquiv_symm_apply, residueForm_apply,
    sectionDifferential_toOpen, modelDifferential_tubeProjection hj, canonicalOpenEquiv_apply]
  rfl

theorem residueFormOn_restrict {W V : Opens M} (h : W ≤ V)
    (η : (canonicalLine E M).sectionsOn V)
    (v : (L.pullback hj).sectionsOn (fiberTube hj.continuous V)) :
    residueFormOn e s hj hz hdj hds W ((canonicalLine E M).restrictSections h η)
      ((L.pullback hj).restrictSections (show fiberTube hj.continuous W ≤
        fiberTube hj.continuous V from fun _ hx ↦ h hx) v) =
    (canonicalLine ℂ D).restrictSections (show fiberTube hj.continuous W ≤
      fiberTube hj.continuous V from fun _ hx ↦ h hx) (residueFormOn e s hj hz hdj hds V η v) := by
  apply Subtype.ext
  funext y
  rw [residueFormOn_apply, restrictSections_apply, restrictSections_apply, restrictSections_apply,
    residueFormOn_apply]
  rfl

theorem residueFormOn_toOpen (W : Opens M) (η : (canonicalLine E M).sections)
    (v : (L.pullback hj).sections) :
    residueFormOn e s hj hz hdj hds W ((canonicalLine E M).toOpen W η)
      ((L.pullback hj).toOpen (fiberTube hj.continuous W) v) =
    (canonicalLine ℂ D).toOpen (fiberTube hj.continuous W) (residueForm e s hj hz hdj hds η v) := by
  apply Subtype.ext
  funext y
  rw [residueFormOn_apply, toOpen_apply, toOpen_apply, toOpen_apply, residueForm_apply]
  rfl

end LineCocycle

end ComplexGeometry
