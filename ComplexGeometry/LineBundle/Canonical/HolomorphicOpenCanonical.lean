module

public import ComplexGeometry.LineBundle.Section.HolomorphicOpenLine
public import ComplexGeometry.LineBundle.Presentation
public import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
public import ComplexGeometry.LineBundle.Canonical.Basic
import ComplexGeometry.Manifold.Canonical.Section.PowerLocal
public import ComplexGeometry.LineBundle.Canonical.CanonicalOpenEquiv

/-!
# The canonical line comparison on all smaller opens
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

variable {X : Type} [TopologicalSpace X] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace ℂ E] [ChartedSpace E X] (U : Opens X)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- In the inherited charts this comparison has multiplier one. -/
@[expose] def canonicalLineIso : ((canonicalLine E X).restrict U).Iso (canonicalLine E U) :=
  LineCocycle.isoOfFactorEq _ _ (by
    intro x
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    exact (transition_subtypeVal hy).symm)

/-- The canonical line isomorphism over an open submanifold has multiplier one. -/
theorem canonicalLineIso_apply (x : U) : (canonicalLineIso E U).hom.val x = 1 := rfl

/-- The ambient canonical sheaf restricted to an open submanifold is its canonical sheaf. -/
@[expose] def canonicalIso : (functor E U).obj (canonicalLine E X).moduleSheaf ≅
    (canonicalLine E U).moduleSheaf :=
  lineIso (canonicalLine E X) U ≪≫ (canonicalLineIso E U).moduleIso

/-- On each smaller open set the forward canonical sheaf map preserves values at ambient points. -/
theorem canonicalIso_hom_apply (V : Opens U) (s : (canonicalLine E X).sectionsOn (ambientOpen U V)) (x : V) :
    ((canonicalIso E U).hom.val.app (op V) s : (canonicalLine E U).sectionsOn V).val x =
      s.val (upEquiv E U V x) := by
  change ((canonicalLineIso E U).hom.mapOn V (lineSections (canonicalLine E X) U V s)).val x = _
  rw [LineCocycle.Hom.mapOn_apply,canonicalLineIso_apply,one_mul]
  rfl

/-- On each smaller open set the inverse canonical sheaf map preserves values at ambient points. -/
theorem canonicalIso_inv_apply (V : Opens U) (s : (canonicalLine E U).sectionsOn V) (x : ambientOpen U V) :
    ((canonicalLine E X).sectionsOn (ambientOpen U V)).subtype
      ((canonicalIso E U).inv.val.app (op V) s) x =
      s.val ((upEquiv E U V).symm x) := by
  change ((canonicalLineIso E U).symm.hom.mapOn V s).val ((upEquiv E U V).symm x) = _
  rw [LineCocycle.Hom.mapOn_apply,LineCocycle.Iso.symm_hom_apply,canonicalLineIso_apply,inv_one,one_mul]

end HolomorphicOpen

end ComplexGeometry
