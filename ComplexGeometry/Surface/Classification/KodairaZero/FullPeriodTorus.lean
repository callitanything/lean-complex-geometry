module

import ComplexGeometry.Surface.Classification.KodairaZero.PeriodRank
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodInverse
import ComplexGeometry.Surface.TorusCover.LatticeLifts
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Exceptional.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import ComplexGeometry.Topology.Betti.Basic
import ComplexGeometry.Manifold.Canonical.Ring.Torsion
import Mathlib.RingTheory.PicardGroup

/-!
# The torus case of Kodaira dimension zero with full periods
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module holomorphicOneForms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ht : 0 < canonicalOrder E X)
  (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) (hb : 4 ≤ firstBettiNumber X)

include hm hk ht hq hb

theorem IsMinimalSurface.torus_of_full_periods_of_kodairaDimension_zero :
    IsComplexTorus E X := by
  obtain ⟨b,U,g,α,hU,hg,hl,hα,hi⟩ := exists_independent_period_lifts hq (by norm_num; exact hb)
  let D : LatticePrimitives E X (Submodule.span ℤ (range b)) := ⟨U,hU,g,α,hg,hl,hα⟩
  let e := finBasisOfFinrankEq ℂ E hm.dimension
  obtain ⟨j, hj⟩ := D.exists_wedge_ne_zero_of_kodairaDimension_zero hm hk hi e
    (by simp) 0
  have hne : j ≠ 0 := by
    intro he
    rw [he, wedge_self] at hj
    exact hj rfl
  have hj' : j = 1 := by omega
  subst j
  have hn : wedge e (α 0) (α 1) ≠ 0 := hj
  have hd := (mem_trivialDegrees_iff_order_dvd E X (canonicalOrder E X)).mpr (dvd_refl _)
  apply isComplexTorus_of_lattice_lifts e.equivFun.symm.toContinuousLinearEquiv b g hU _ hl
  intro i
  apply isLocalDiffeomorphAt_of_planeWedge e
  · filter_upwards [(U i).isOpen.eventually_mem (hU i)] with y hy j using hg i j y hy
  have hw : planeWedge e ((α 0).val i).toLinearMap ((α 1).val i).toLinearMap ≠ 0 :=
    nowhere_zero_of_torsion ht hd (wedge e (α 0) (α 1)).property
      (fun h ↦ hn (Subtype.ext h)) i
  rw [hα i _ i (hU i), hα i _ i (hU i)] at hw
  exact hw

end ComplexGeometry
