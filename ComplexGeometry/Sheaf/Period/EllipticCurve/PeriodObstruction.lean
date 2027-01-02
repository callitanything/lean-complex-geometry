module

import ComplexGeometry.Topology.Cohomology.Integral.ConstantPullback
import ComplexGeometry.Curve.NoMaps
import ComplexGeometry.Sheaf.Period.EllipticCurve.EllipticPeriods
import ComplexGeometry.Torus.Basic
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The obstruction to two integral periods with nonreal ratio
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [CompactSpace X]
  (ha : algebraicDimension E X = 0)

include ha

/-- In algebraic dimension zero both prescribed pullbacks from an elliptic
curve vanish. This concerns the original integral classes. -/
theorem integral_periods_eq_zero_of_pos_im {τ : ℂ} (hτ : 0 < τ.im)
    {x y : Hs (GX (TopCat.of X) ℤ) 1}
    (hxy : τ • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y) :
    x = 0 ∧ y = 0 := by
  let L := (normalizedPeriodPair hτ).lattice
  let T := AddAction.orbitRel.Quotient L ℂ
  let : CompactSpace T := compactSpace_complexTorus L
  obtain ⟨a,b,he⟩ := exists_ellipticPeriodClasses (E := E) (X := X) hτ
  obtain ⟨f,hf,hx,hy⟩ := he x y hxy
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hc : (⟨f,hf.continuous⟩ : C(X,T)) = ContinuousMap.const X (f x₀) :=
    ContinuousMap.ext fun z ↦ curveMap_eq_of_algebraicDimension_zero ha hf z x₀
  have h (u : Hs (GX (TopCat.of T) ℤ) 1) :
      BaseMap.pullConstant (TopCat.ofHom (⟨f,hf.continuous⟩ : C(X,T))) ℤ 1 u = 0 := by
    rw [hc]
    exact pullConstant_integer_one_const _ _
  exact ⟨hx.symm.trans (h a), hy.symm.trans (h b)⟩

theorem integral_periods_eq_zero_of_im_ne_zero {τ : ℂ} (hτ : τ.im ≠ 0)
    {x y : Hs (GX (TopCat.of X) ℤ) 1}
    (hxy : τ • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y) :
    x = 0 ∧ y = 0 := by
  rcases lt_or_gt_of_ne hτ with h | h
  · have ht : 0 < (-τ).im := by simpa using h
    have he : (-τ) • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 (-y) := by
      rw [neg_smul, hxy, map_neg]
    simpa only [neg_eq_zero] using integral_periods_eq_zero_of_pos_im ha ht he
  exact integral_periods_eq_zero_of_pos_im ha h hxy

end ComplexGeometry
