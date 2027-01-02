module

import ComplexGeometry.Surface.Elliptic.Classification.FiberTorsionGenus
import ComplexGeometry.Surface.Elliptic.Classification.PositiveGenusSubmersion
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.Exceptional.Basic
import ComplexGeometry.Curve.Canonical.OneFormSection
import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodIndependence
import ComplexGeometry.Manifold.OneForm.Period.CurvePullback
import ComplexGeometry.Manifold.OneForm.Period.Descent
import ComplexGeometry.Manifold.OneForm.Period.PeriodCurve
import ComplexGeometry.Manifold.Canonical.Ring.GrowthMultiples

/-!
# The bielliptic case of Kodaira dimension zero with full periods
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
  (hq : finrank ℂ (holomorphicCohomology E X 1) = 1) (hb : firstBettiNumber X = 2)

include hm hk ht hq hb

theorem IsMinimalSurface.bielliptic_of_full_periods_of_kodairaDimension_zero :
    IsBiellipticSurface E X := by
  obtain ⟨b,U,g,α,hU,hg,hl,hα,hi⟩ := exists_independent_period_lifts hq (by norm_num; exact hb.ge)
  let D : LatticePrimitives E X (Submodule.span ℤ (range b)) := ⟨U,hU,g,α,hg,hl,hα⟩
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  let u := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ)
    (by simp [hm.dimension, finrank_prod])
  have hc (j : Fin 1) : ∀ x v w, (D.forms 0).val x v * (D.forms j).val x w =
      (D.forms 0).val x w * (D.forms j).val x v := by
    rw [Subsingleton.elim j 0]
    intro x v w
    exact mul_comm _ _
  obtain ⟨C,t,c,h,hT,hK,hC,hn,p,hp,hs,ho,hf,r,hr,he⟩ :=
    D.exists_period_curve u (hi.ne_zero 0) hc
  obtain ⟨A,hA⟩ := D.exists_curve_primitives hp hs ho hr he
  subst r
  have hpos : 0 < curveGenus C := by
    change 1 ≤ curveGenus C
    simpa using card_le_curveGenus (D.linearIndependent_of_comp A hp he hi)
  have f : IsEllipticFibration E p :=
    ⟨hp,hp.continuous.isProperMap,inferInstance,hf,hm.dimension,
      genus_regularFiber_eq_one_of_canonicalOrder_pos hp ht hf u⟩
  exact ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,hm.dimension⟩,hb,
    f.hasEllipticBundle_of_ne_one (hm.isRelativelyMinimal p) hpos (by simp [hk])⟩

end ComplexGeometry
